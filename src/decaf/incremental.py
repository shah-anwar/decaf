"""Three-tier SCC-aware incremental evaluator for DeCAF v0.7.0."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from fractions import Fraction

from .errors import DecafError
from .evaluate import (
    _choose_subset,
    _components,
    _cond_vertex_of,
    _cone,
    _domain_size,
    _Engine,
    _merge,
    _min_conditioning_set,
    _reduce,
    _result,
    evaluate_conditioned,
)
from .flatten import _grounded
from .moves import (
    MoveEvent,
    add_choice_option,
    add_composite,
    add_entry,
    add_hub_gate,
    add_missing_gap,
    add_record,
    add_record_gate,
    add_reply,
    add_supersede,
    annotate_gate,
    apply_move,
    confirm_inquiry,
    open_inquiry,
    refute_inquiry,
)
from .templates import (
    composite_value,
    hub_state,
    hub_value,
    option_value,
    record_gate_value,
    record_state,
)
from .types import (
    ArgId,
    AttackEdge,
    ChoiceHub,
    CompositeGate,
    DeCAF,
    EvaluationResult,
    HubGate,
    HubId,
    HubState,
    Label,
    Record,
    RecordGate,
    RecordId,
    RecordState,
    Reliance,
)
from .validation import MacroGraph, Vertex, validate

__all__ = ["IncrementalEvaluator", "IncrementalUpdate"]

_Node = tuple[str, str]
_COND_KINDS = frozenset(("hub", "record", "gate"))


@dataclass(frozen=True, slots=True)
class IncrementalUpdate:
    tier: int
    changed_arguments: frozenset[ArgId]
    recomputed_trees: int
    recomputed_worlds: int
    result: EvaluationResult


@dataclass(slots=True)
class _SinkWorldCache:
    """Cached fixed inputs per conditioned world for a sink tree (deg+_Mac == 0)."""

    world_fixed: list[dict[_Node, Label]] = field(default_factory=list)


class IncrementalEvaluator:
    """3-tier SCC-aware incremental evaluator with exact parity to `evaluate_conditioned`.

    - Tier 1: O(1) ordinary-reply admission + intra-tree SCC ancestor walk (and local
      cached-world sink-tree resweep when inside a conditioned cone).
    - Tier 2: Topological macro-DAG dirty queue propagating changed Records / Hubs / Gates.
    - Tier 3: Selective K_min refresh and component re-conditioning when fork topology
      or conditioned-cone inputs change.
    """

    def __init__(
        self,
        initial: DeCAF | None = None,
        *,
        max_worlds: int | None = None,
    ) -> None:
        if max_worlds is not None and (type(max_worlds) is not int or max_worlds < 0):
            raise DecafError("max_worlds must be a non-negative integer or None")
        self._max_worlds = max_worlds
        self._fw_cache: DeCAF | None = None
        self._dirty_fw = False

        # Mutable authoritative backing store (materialised lazily into DeCAF).
        fw = DeCAF() if initial is None else initial
        self._arguments: set[ArgId] = set(fw.arguments)
        self._attacks: list[AttackEdge] = list(fw.attacks)
        self._records: dict[RecordId, Record] = {r.id: r for r in fw.records}
        self._record_gates: dict[ArgId, RecordGate] = {g.id: g for g in fw.record_gates}
        self._composites: dict[ArgId, CompositeGate] = {g.id: g for g in fw.composites}
        self._choice_hubs: dict[HubId, ChoiceHub] = {h.id: h for h in fw.choice_hubs}
        self._hub_gates: dict[ArgId, HubGate] = {g.id: g for g in fw.hub_gates}
        self._reliances: list[Reliance] = list(fw.reliances)
        self._argument_types: dict[ArgId, str] = dict(fw.argument_types)
        self._template_refs: dict[ArgId, dict[str, ArgId]] = {
            k: dict(v) for k, v in fw.template_refs.items()
        }

        # Graph & baseline state.
        self._graph: MacroGraph = validate(fw)
        self._fw_cache = fw
        self._tree_of: dict[ArgId, ArgId] = dict(self._graph.tree_of)
        self._tree_args: dict[ArgId, list[ArgId]] = {
            root: list(args) for root, args in self._graph.trees.items()
        }
        self._tree_attacks: dict[ArgId, list[tuple[_Node, _Node]]] = {
            root: [] for root in self._tree_args
        }
        self._tree_record_gates: dict[ArgId, list[ArgId]] = {
            root: [] for root in self._tree_args
        }
        self._tree_composites: dict[ArgId, list[ArgId]] = {
            root: [] for root in self._tree_args
        }
        self._tree_hub_gates: dict[ArgId, list[ArgId]] = {
            root: [] for root in self._tree_args
        }
        self._tree_ext_rels: dict[ArgId, set[ArgId]] = {
            root: set() for root in self._tree_args
        }
        self._tree_helpers: dict[ArgId, list[_Node]] = {
            root: [] for root in self._tree_args
        }
        self._incoming: dict[ArgId, list[ArgId]] = {a: [] for a in self._arguments}
        self._outgoing_att: dict[ArgId, list[ArgId]] = {a: [] for a in self._arguments}
        self._mutual_nbs: dict[ArgId, list[ArgId]] = {a: [] for a in self._arguments}
        self._arg_ext_rels: dict[ArgId, list[ArgId]] = {a: [] for a in self._arguments}
        self._arg_hg_rels: dict[ArgId, list[ArgId]] = {a: [] for a in self._arguments}

        # Baseline (unconditioned) and conditioned states.
        self._base_labels: dict[ArgId, Label] = {}
        self._base_values: dict[ArgId, Label] = {}
        self._base_hubs: dict[HubId, HubState] = {}
        self._base_records: dict[RecordId, RecordState] = {}

        self._cond_labels: dict[ArgId, Label] = {}
        self._cond_values: dict[ArgId, Label] = {}
        self._cond_selected: frozenset[str] = frozenset()
        self._cond_omitted: frozenset[Vertex] = frozenset()
        self._cond_cone_trees: set[ArgId] = set()
        self._sink_caches: dict[ArgId, _SinkWorldCache] = {}
        self._world_count: int = 0
        self._last_result: EvaluationResult = evaluate_conditioned(fw, max_worlds=max_worlds)
        self._rebuild_from_framework(fw)

    @property
    def framework(self) -> DeCAF:
        """Lazily materialise the current immutable DeCAF snapshot."""
        if self._fw_cache is None or self._dirty_fw:
            self._fw_cache = DeCAF(
                arguments=frozenset(self._arguments),
                attacks=tuple(self._attacks),
                records=tuple(self._records.values()),
                record_gates=tuple(self._record_gates.values()),
                composites=tuple(self._composites.values()),
                choice_hubs=tuple(self._choice_hubs.values()),
                hub_gates=tuple(self._hub_gates.values()),
                reliances=tuple(self._reliances),
                argument_types=self._argument_types,
                template_refs=self._template_refs,
            )
            self._dirty_fw = False
        return self._fw_cache

    @property
    def result(self) -> EvaluationResult:
        return self._last_result

    def _rebuild_from_framework(self, fw: DeCAF) -> None:
        self._arguments = set(fw.arguments)
        self._attacks = list(fw.attacks)
        self._records = {r.id: r for r in fw.records}
        self._record_gates = {g.id: g for g in fw.record_gates}
        self._composites = {g.id: g for g in fw.composites}
        self._choice_hubs = {h.id: h for h in fw.choice_hubs}
        self._hub_gates = {g.id: g for g in fw.hub_gates}
        self._reliances = list(fw.reliances)
        self._argument_types = dict(fw.argument_types)
        self._template_refs = {k: dict(v) for k, v in fw.template_refs.items()}
        self._fw_cache = fw
        self._dirty_fw = False

        self._graph = validate(fw)
        self._tree_of = dict(self._graph.tree_of)
        self._tree_args = {root: list(args) for root, args in self._graph.trees.items()}
        self._tree_attacks = {root: [] for root in self._tree_args}
        self._tree_record_gates = {root: [] for root in self._tree_args}
        self._tree_composites = {root: [] for root in self._tree_args}
        self._tree_hub_gates = {root: [] for root in self._tree_args}
        self._tree_ext_rels = {root: set() for root in self._tree_args}
        self._tree_helpers = {root: [] for root in self._tree_args}
        self._incoming = {a: [] for a in self._arguments}
        self._outgoing_att = {a: [] for a in self._arguments}
        self._mutual_nbs = {a: [] for a in self._arguments}
        self._arg_ext_rels = {a: [] for a in self._arguments}
        self._arg_hg_rels = {a: [] for a in self._arguments}

        for edge in fw.attacks:
            troot = self._tree_of[edge.source]
            self._tree_attacks[troot].append((("arg", edge.source), ("arg", edge.target)))
            self._incoming[edge.target].append(edge.source)
            self._outgoing_att[edge.source].append(edge.target)
            if edge.mutual:
                self._mutual_nbs[edge.source].append(edge.target)
        for rg in fw.record_gates:
            troot = self._tree_of[rg.id]
            self._tree_record_gates[troot].append(rg.id)
            self._tree_attacks[troot].append((("virtual", rg.id), ("arg", rg.id)))
        for cg in fw.composites:
            troot = self._tree_of[cg.id]
            self._tree_composites[troot].append(cg.id)
            self._tree_attacks[troot].append((("virtual", cg.id), ("arg", cg.id)))
        for hg in fw.hub_gates:
            troot = self._tree_of[hg.id]
            self._tree_hub_gates[troot].append(hg.id)
            self._tree_attacks[troot].append((("virtual", hg.id), ("arg", hg.id)))
        for rel in fw.reliances:
            troot = self._tree_of[rel.target]
            if rel.source in self._hub_gates:
                helper = ("hub_gate_rel", rel.source)
                self._tree_helpers[troot].append(helper)
                self._tree_attacks[troot].append((("arg", rel.source), helper))
                self._tree_attacks[troot].append((helper, ("arg", rel.target)))
                self._arg_hg_rels[rel.target].append(rel.source)
            else:
                helper = ("ext_rel", rel.source)
                self._tree_ext_rels[troot].add(rel.source)
                self._tree_attacks[troot].append((helper, ("arg", rel.target)))
                self._arg_ext_rels[rel.target].append(rel.source)

        # Evaluate full baseline & conditioned state once.
        self._base_labels = {}
        self._base_values = {}
        self._base_hubs = {}
        self._base_records = {}
        for v in self._graph.topological_order:
            self._eval_baseline_vertex(v)
        self._recompute_all_conditioning()

    def _fixed_inputs_for_tree(self, troot: ArgId) -> dict[_Node, Label]:
        fixed: dict[_Node, Label] = {
            ("ext_rel", src): self._base_labels[src].complement()
            for src in self._tree_ext_rels[troot]
        }
        for rg_id in self._tree_record_gates[troot]:
            rg = self._record_gates[rg_id]
            val = record_gate_value(rg, self._records[rg.record_id], self._base_records[rg.record_id])
            self._base_values[rg_id] = val
            fixed[("virtual", rg_id)] = val.complement()
        for cg_id in self._tree_composites[troot]:
            cg = self._composites[cg_id]
            inputs = {inp: self._base_labels[inp] for inp in cg.inputs}
            val = composite_value(cg, inputs)
            self._base_values[cg_id] = val
            fixed[("virtual", cg_id)] = val.complement()
        for hg_id in self._tree_hub_gates[troot]:
            hg = self._hub_gates[hg_id]
            hstate = self._base_hubs[hg.source_hub]
            opt_vals = {arg: option_value(hg.beta.get(arg)) for arg in hstate.survivors}
            val = hub_value(hg.template, hstate, opt_vals)
            self._base_values[hg_id] = val
            fixed[("virtual", hg_id)] = val.complement()
        return fixed

    def _eval_tree_labels(
        self, troot: ArgId, fixed: Mapping[_Node, Label]
    ) -> dict[ArgId, Label]:
        nodes: list[_Node] = (
            [("arg", a) for a in self._tree_args[troot]]
            + self._tree_helpers[troot]
            + list(fixed)
        )
        local = _grounded(nodes, self._tree_attacks[troot], fixed)
        return {a: local[("arg", a)] for a in self._tree_args[troot]}

    def _eval_baseline_vertex(self, vertex: Vertex) -> bool:
        """Evaluate one macro vertex in baseline; return True if any output changed."""
        kind, name = vertex
        if kind == "hub":
            new_h = hub_state(self._choice_hubs[name], self._base_labels)
            changed = self._base_hubs.get(name) != new_h
            self._base_hubs[name] = new_h
            return changed
        if kind == "record":
            new_r = record_state(self._records[name], self._base_labels)
            changed = self._base_records.get(name) != new_r
            self._base_records[name] = new_r
            return changed
        if kind == "gate":
            return True

        fixed = self._fixed_inputs_for_tree(name)
        new_labels = self._eval_tree_labels(name, fixed)
        changed = False
        for a, lbl in new_labels.items():
            if self._base_labels.get(a) is not lbl:
                changed = True
            self._base_labels[a] = lbl
        return changed

    def _recompute_all_conditioning(self) -> int:
        """Recompute K_min, conditioned labels, and sink-tree world caches."""
        graph = self._graph
        outgoing_red = _reduce(graph, self._base_labels, self._base_hubs, self._base_records)
        req_names = _min_conditioning_set(outgoing_red)
        requested = frozenset(_cond_vertex_of(graph, n) for n in req_names)

        self._cond_labels = dict(self._base_labels)
        self._cond_values = dict(self._base_values)
        self._sink_caches = {}
        self._cond_cone_trees = set()

        if not requested:
            self._cond_selected = frozenset()
            self._cond_omitted = frozenset()
            self._world_count = 0
            self._last_result = _result(
                graph,
                dict(self._cond_labels),
                dict(self._cond_values),
            )
            return 0

        # Build lightweight baseline _State view for budget selection & sweep.
        # Sync graph/tree indices from engine.graph (mutual rebuts on a tree root can change
        # its lexicographic component representative).
        engine = _Engine(self.framework)
        graph = engine.graph
        self._graph = graph
        self._tree_of = dict(graph.tree_of)
        self._tree_args = {root: list(args) for root, args in graph.trees.items()}
        self._tree_attacks = {root: [] for root in self._tree_args}
        self._tree_record_gates = {root: [] for root in self._tree_args}
        self._tree_composites = {root: [] for root in self._tree_args}
        self._tree_hub_gates = {root: [] for root in self._tree_args}
        self._tree_ext_rels = {root: set() for root in self._tree_args}
        self._tree_helpers = {root: [] for root in self._tree_args}
        for edge in self._attacks:
            troot = self._tree_of[edge.source]
            self._tree_attacks[troot].append((("arg", edge.source), ("arg", edge.target)))
        for rg in self._record_gates.values():
            troot = self._tree_of[rg.id]
            self._tree_record_gates[troot].append(rg.id)
            self._tree_attacks[troot].append((("virtual", rg.id), ("arg", rg.id)))
        for cg in self._composites.values():
            troot = self._tree_of[cg.id]
            self._tree_composites[troot].append(cg.id)
            self._tree_attacks[troot].append((("virtual", cg.id), ("arg", cg.id)))
        for hg in self._hub_gates.values():
            troot = self._tree_of[hg.id]
            self._tree_hub_gates[troot].append(hg.id)
            self._tree_attacks[troot].append((("virtual", hg.id), ("arg", hg.id)))
        for rel in self._reliances:
            troot = self._tree_of[rel.target]
            if rel.source in self._hub_gates:
                helper = ("hub_gate_rel", rel.source)
                self._tree_helpers[troot].append(helper)
                self._tree_attacks[troot].append((("arg", rel.source), helper))
                self._tree_attacks[troot].append((helper, ("arg", rel.target)))
            else:
                helper = ("ext_rel", rel.source)
                self._tree_ext_rels[troot].add(rel.source)
                self._tree_attacks[troot].append((helper, ("arg", rel.target)))

        position = {v: i for i, v in enumerate(graph.topological_order)}
        depth: dict[Vertex, int] = dict.fromkeys(graph.topological_order, 0)
        for v in graph.topological_order:
            nd = depth[v] + 1
            for t in graph.outgoing[v]:
                if nd > depth[t]:
                    depth[t] = nd

        base_state = engine.baseline()
        outgoing_red = _reduce(graph, base_state.labels, base_state.hubs, base_state.records)
        req_names = _min_conditioning_set(outgoing_red)
        requested = frozenset(_cond_vertex_of(graph, n) for n in req_names)
        ordered_req = sorted(requested, key=lambda v: (depth[v], v[0], v[1]))
        req_cones = {v: _cone(graph, v) for v in ordered_req}
        selected_cones = (
            req_cones
            if self._max_worlds is None
            else _choose_subset(graph, req_cones, base_state, self._max_worlds)
        )
        omitted: set[Vertex] = set()
        for v, cone in req_cones.items():
            if v not in selected_cones:
                omitted.update(cone)

        used: set[str] = set()
        count = 0
        for subgroup, subcones in _components(selected_cones):
            chosen = frozenset(subgroup)
            used.update(v[1] for v in chosen)
            cone = set().union(*subcones.values())
            order = tuple(sorted(cone, key=position.__getitem__))
            sink_trees = [
                v[1]
                for v in order
                if v[0] == "tree" and not graph.outgoing[v]
            ]
            for st in sink_trees:
                self._sink_caches[st] = _SinkWorldCache()
            for v in order:
                if v[0] == "tree":
                    self._cond_cone_trees.add(v[1])

            label_cons: dict[str, Label] = {}
            value_cons: dict[str, Label] = {}
            for i, run in enumerate(engine.sweep(order, chosen, base_state)):
                label_run = run.labels.maps[0]
                value_run = run.values.maps[0]
                _merge(label_cons, label_run, i == 0)
                _merge(value_cons, value_run, i == 0)
                # Cache per-world fixed inputs on sink trees for Tier-1 local resweeps!
                for st in sink_trees:
                    fixed_w: dict[_Node, Label] = {
                        ("ext_rel", src): (
                            run.gate_choices[src]
                            if src in run.gate_choices
                            else run.labels[src]
                        ).complement()
                        for src in self._tree_ext_rels[st]
                    }
                    for rg_id in self._tree_record_gates[st]:
                        fixed_w[("virtual", rg_id)] = run.values[rg_id].complement()
                    for cg_id in self._tree_composites[st]:
                        fixed_w[("virtual", cg_id)] = run.values[cg_id].complement()
                    for hg_id in self._tree_hub_gates[st]:
                        fixed_w[("virtual", hg_id)] = run.values[hg_id].complement()
                    self._sink_caches[st].world_fixed.append(fixed_w)
                count += 1
            self._cond_labels.update(label_cons)
            self._cond_values.update(value_cons)

        self._cond_selected = frozenset(used)
        self._cond_omitted = frozenset(omitted)
        self._world_count = count
        self._last_result = _result(
            graph,
            dict(self._cond_labels),
            dict(self._cond_values),
            self._cond_selected,
            self._world_count,
            self._cond_omitted,
        )
        return count

    def _is_sink_tree(self, troot: ArgId) -> bool:
        return not self._graph.outgoing[("tree", troot)]

    def _resweep_sink_tree(self, troot: ArgId) -> tuple[int, set[ArgId]]:
        """Re-evaluate a sink tree locally over its cached world inputs (Tier 1/2)."""
        cache = self._sink_caches[troot]
        consensus: dict[ArgId, Label] = {}
        for i, fixed_w in enumerate(cache.world_fixed):
            run_labels = self._eval_tree_labels(troot, fixed_w)
            _merge(consensus, run_labels, i == 0)
        changed: set[ArgId] = set()
        for arg, lbl in consensus.items():
            if self._cond_labels.get(arg) is not lbl:
                changed.add(arg)
            self._cond_labels[arg] = lbl
        return len(cache.world_fixed), changed

    def _scc_walk_update(self, troot: ArgId, start_arg: ArgId) -> set[ArgId]:
        """Tier-1 intra-tree SCC ancestor walk from `start_arg` towards tree root.

        For pure ordinary attacks without mutual cycles on the path, updates each ancestor
        in O(deg) and stops immediately at the first unchanged argument. Falls back to
        local tree `_grounded` if a mutual-rebut SCC is encountered on the path.
        """
        changed: set[ArgId] = set()
        cur: ArgId | None = start_arg
        visited: set[ArgId] = set()
        while cur is not None and cur not in visited:
            visited.add(cur)
            if self._mutual_nbs[cur]:
                # Mutual-rebut cluster encountered: exact local grounded on this single tree.
                fixed = self._fixed_inputs_for_tree(troot)
                new_labels = self._eval_tree_labels(troot, fixed)
                for a, lbl in new_labels.items():
                    if self._base_labels.get(a) is not lbl:
                        changed.add(a)
                    self._base_labels[a] = lbl
                return changed

            # Compute grounded label of `cur` from its immediate attackers & reliances.
            att_labels = [self._base_labels[a] for a in self._incoming[cur]]
            for src in self._arg_ext_rels[cur]:
                att_labels.append(self._base_labels[src].complement())
            for hg_src in self._arg_hg_rels[cur]:
                att_labels.append(self._base_labels[hg_src].complement())
            if cur in self._base_values:
                att_labels.append(self._base_values[cur].complement())

            if any(lbl is Label.IN for lbl in att_labels):
                new_lbl = Label.OUT
            elif all(lbl is Label.OUT for lbl in att_labels):
                new_lbl = Label.IN
            else:
                new_lbl = Label.UNDEC

            if self._base_labels.get(cur) is new_lbl:
                break
            self._base_labels[cur] = new_lbl
            changed.add(cur)

            # Follow unique outgoing non-mutual attack edge (forest invariant).
            outs = self._outgoing_att[cur]
            cur = outs[0] if len(outs) == 1 else None
        return changed

    def add_reply(
        self,
        arg_id: ArgId,
        target_id: ArgId | None = None,
        *,
        mutual: bool = False,
        reliances: Iterable[ArgId] = (),
        argument_type: str | None = None,
        template_refs: Mapping[str, ArgId] | None = None,
    ) -> IncrementalUpdate:
        """Apply `add_reply` with Tier-1 fast path for ordinary single-target replies."""
        rel_tuple = tuple(reliances)
        can_fast = (
            target_id is not None
            and not rel_tuple
            and not template_refs
            and arg_id not in self._arguments
            and arg_id not in self._records
            and arg_id not in self._choice_hubs
            and target_id in self._arguments
            and not (mutual and target_id in self._hub_gates)
        )
        if not can_fast:
            fw_new = add_reply(
                self.framework,
                arg_id,
                target_id,
                mutual=mutual,
                reliances=rel_tuple,
                argument_type=argument_type,
                template_refs=template_refs,
            )
            return self._apply_structural(fw_new)

        # Tier-1 O(1) admission & in-place mutation of the existing reply tree!
        assert target_id is not None
        troot = self._tree_of[target_id]
        self._arguments.add(arg_id)
        self._tree_of[arg_id] = troot
        self._tree_args[troot].append(arg_id)
        self._incoming[arg_id] = []
        self._outgoing_att[arg_id] = []
        self._mutual_nbs[arg_id] = []
        self._arg_ext_rels[arg_id] = []
        self._arg_hg_rels[arg_id] = []
        if argument_type is not None:
            self._argument_types[arg_id] = argument_type

        self._attacks.append(AttackEdge(arg_id, target_id, mutual=mutual))
        self._tree_attacks[troot].append((("arg", arg_id), ("arg", target_id)))
        self._incoming[target_id].append(arg_id)
        self._outgoing_att[arg_id].append(target_id)
        if mutual:
            self._attacks.append(AttackEdge(target_id, arg_id, mutual=True))
            self._tree_attacks[troot].append((("arg", target_id), ("arg", arg_id)))
            self._incoming[arg_id].append(target_id)
            self._outgoing_att[target_id].append(arg_id)
            self._mutual_nbs[arg_id].append(target_id)
            self._mutual_nbs[target_id].append(arg_id)
        self._dirty_fw = True

        # Capture pre-update domain sizes BEFORE _scc_walk_update mutates _base_labels!
        old_domains = {
            v: _domain_size(
                self._graph, v, self._base_labels, self._base_hubs, self._base_records
            )
            for v in self._graph.topological_order
            if v[0] in _COND_KINDS
        }
        old_cond = dict(self._cond_labels)
        base_changed = self._scc_walk_update(troot, arg_id)
        # Update cond_labels for newly added arg & baseline changes outside conditioned cones.
        if troot not in self._cond_cone_trees:
            for a in base_changed:
                self._cond_labels[a] = self._base_labels[a]

        # Check if this tree's macro-exit changed.
        tree_vertex: Vertex = ("tree", troot)
        outgoing_targets = self._graph.outgoing[tree_vertex]
        if not outgoing_targets:
            # Sink tree! Either outside all conditioned cones (Tier 1 done!)
            # or inside a conditioned cone (local cached-world resweep, Tier 1!).
            worlds = 0
            if troot in self._sink_caches:
                worlds, _ = self._resweep_sink_tree(troot)
            else:
                self._cond_labels[arg_id] = self._base_labels[arg_id]
            self._refresh_result_fast(troot)
            changed_all = frozenset(
                a for a in self._arguments if old_cond.get(a) is not self._cond_labels.get(a)
            )
            return IncrementalUpdate(1, changed_all, 1, worlds, self._last_result)

        # Non-sink tree: check whether its distinguished root (the macro exit) changed!
        exit_changed = any(
            a in base_changed
            for a in self._tree_args[troot]
            if (
                a in self._record_gates
                or a in self._composites
                or any(a in h.options for h in self._choice_hubs.values())
                or any(
                    any(e.arg_id == a for e in r.entries)
                    or any(b.arg_id == a for b in r.supersedes)
                    for r in self._records.values()
                )
            )
        )
        if not exit_changed and troot not in self._cond_cone_trees:
            self._cond_labels[arg_id] = self._base_labels[arg_id]
            self._refresh_result_fast(troot)
            changed_all = frozenset(
                a
                for a in self._arguments
                if old_cond.get(a) is not self._cond_labels.get(a)
            )
            return IncrementalUpdate(1, changed_all, 1, 0, self._last_result)

        # Tier 2 / Tier 3 propagation along downstream macro-DAG!
        return self._propagate_downstream(tree_vertex, old_cond, old_domains)

    def _refresh_result_fast(self, touched_tree: ArgId) -> None:
        """Rebuild EvaluationResult without re-running full validate() on Tier-1 moves."""
        # Update graph.trees for the single touched tree only.
        new_trees = dict(self._graph.trees)
        new_trees[touched_tree] = tuple(self._tree_args[touched_tree])
        new_tree_of = dict(self._tree_of)
        self._graph = MacroGraph(
            extended_attacks=self._graph.extended_attacks,
            trees=new_trees,
            tree_of=new_tree_of,
            records=self._graph.records,
            record_gates=self._graph.record_gates,
            composites=self._graph.composites,
            choice_hubs=self._graph.choice_hubs,
            hub_gates=self._graph.hub_gates,
            outgoing=self._graph.outgoing,
            topological_order=self._graph.topological_order,
            records_side=self._graph.records_side,
            record_has_active_gates=self._graph.record_has_active_gates,
            record_has_history_gates=self._graph.record_has_history_gates,
        )
        self._last_result = _result(
            self._graph,
            dict(self._cond_labels),
            dict(self._cond_values),
            self._cond_selected,
            self._world_count,
            self._cond_omitted,
        )

    def _propagate_downstream(
        self,
        start_vertex: Vertex,
        old_cond: Mapping[ArgId, Label],
        old_domains: Mapping[Vertex, int],
    ) -> IncrementalUpdate:
        """Tier 2 topological dirty-queue propagation, escalating to Tier 3 iff cones changed."""
        graph = self._graph
        pos = {v: i for i, v in enumerate(graph.topological_order)}

        dirty: set[Vertex] = set(graph.outgoing[start_vertex])
        recomputed_trees = 1
        touched_cond_cone = start_vertex[0] == "tree" and start_vertex[1] in self._cond_cone_trees
        for v in graph.topological_order:
            if v not in dirty:
                continue
            if v[0] == "tree" and v[1] in self._cond_cone_trees:
                touched_cond_cone = True
            if v[0] in _COND_KINDS and v[1] in self._cond_selected:
                touched_cond_cone = True
            changed = self._eval_baseline_vertex(v)
            if v[0] == "tree":
                recomputed_trees += 1
            if changed:
                dirty.update(graph.outgoing[v])

        new_domains = {
            v: _domain_size(graph, v, self._base_labels, self._base_hubs, self._base_records)
            for v in graph.topological_order
            if v[0] in _COND_KINDS
        }
        cones_changed = touched_cond_cone or any(
            (old_domains[v] == 1) != (new_domains[v] == 1)
            or (
                old_domains[v] != new_domains[v]
                and (v[1] in self._cond_selected or bool(self._cond_omitted))
            )
            for v in old_domains
        )

        # Ensure graph.trees reflects any newly added argument before producing result.
        if start_vertex[0] == "tree":
            new_trees = dict(self._graph.trees)
            new_trees[start_vertex[1]] = tuple(self._tree_args[start_vertex[1]])
            self._graph = MacroGraph(
                extended_attacks=self._graph.extended_attacks,
                trees=new_trees,
                tree_of=dict(self._tree_of),
                records=self._graph.records,
                record_gates=self._graph.record_gates,
                composites=self._graph.composites,
                choice_hubs=self._graph.choice_hubs,
                hub_gates=self._graph.hub_gates,
                outgoing=self._graph.outgoing,
                topological_order=self._graph.topological_order,
                records_side=self._graph.records_side,
                record_has_active_gates=self._graph.record_has_active_gates,
                record_has_history_gates=self._graph.record_has_history_gates,
            )

        if not cones_changed:
            # Tier 2 complete without re-running conditioning!
            for v in sorted(dirty, key=pos.__getitem__):
                if v[0] == "tree" and v[1] not in self._cond_cone_trees:
                    for a in self._tree_args[v[1]]:
                        self._cond_labels[a] = self._base_labels[a]
                    for g in (
                        *self._tree_record_gates[v[1]],
                        *self._tree_composites[v[1]],
                        *self._tree_hub_gates[v[1]],
                    ):
                        self._cond_values[g] = self._base_values[g]
            if start_vertex[0] == "tree" and start_vertex[1] not in self._cond_cone_trees:
                for a in self._tree_args[start_vertex[1]]:
                    self._cond_labels[a] = self._base_labels[a]
            self._last_result = _result(
                self._graph,
                dict(self._cond_labels),
                dict(self._cond_values),
                self._cond_selected,
                self._world_count,
                self._cond_omitted,
            )
            changed_all = frozenset(
                a for a in self._arguments if old_cond.get(a) is not self._cond_labels.get(a)
            )
            return IncrementalUpdate(2, changed_all, recomputed_trees, 0, self._last_result)

        # Tier 3: selective conditioning refresh.
        worlds = self._recompute_all_conditioning()
        changed_all = frozenset(
            a for a in self._arguments if old_cond.get(a) is not self._cond_labels.get(a)
        )
        return IncrementalUpdate(3, changed_all, recomputed_trees, worlds, self._last_result)

    def _apply_structural(self, fw_new: DeCAF) -> IncrementalUpdate:
        old_cond = dict(self._cond_labels)
        self._rebuild_from_framework(fw_new)
        changed_all = frozenset(
            a for a in self._arguments if old_cond.get(a) is not self._cond_labels.get(a)
        )
        tier = 3 if self._cond_selected else 2
        return IncrementalUpdate(
            tier,
            changed_all,
            len(self._tree_args),
            self._world_count,
            self._last_result,
        )

    # Full v0.7.0 append-only move surface:
    def add_record(
        self, record_id: RecordId, *, variable: str | None = None, subject: str | None = None
    ) -> IncrementalUpdate:
        return self._apply_structural(
            add_record(self.framework, record_id, variable=variable, subject=subject)
        )

    def add_entry(
        self,
        record_id: RecordId,
        entry_id: ArgId,
        *,
        value: object = None,
        rank: int | float | Fraction | None = None,
        metadata: object = None,
        reliances: Iterable[ArgId] = (),
    ) -> IncrementalUpdate:
        return self._apply_structural(
            add_entry(
                self.framework,
                record_id,
                entry_id,
                value=value,
                rank=rank,
                metadata=metadata,
                reliances=reliances,
            )
        )

    def add_missing_gap(
        self,
        record_id: RecordId,
        gap_id: ArgId,
        *,
        rank: int | float | Fraction | None = None,
        metadata: object = None,
    ) -> IncrementalUpdate:
        return self._apply_structural(
            add_missing_gap(self.framework, record_id, gap_id, rank=rank, metadata=metadata)
        )

    def add_supersede(
        self,
        record_id: RecordId,
        bar_id: ArgId,
        entry_id: ArgId,
        *,
        value: object = None,
        bar_rank: int | float | Fraction | None = None,
        entry_rank: int | float | Fraction | None = None,
        scheme: str = "supersede",
        metadata: object = None,
    ) -> IncrementalUpdate:
        return self._apply_structural(
            add_supersede(
                self.framework,
                record_id,
                bar_id,
                entry_id,
                value=value,
                bar_rank=bar_rank,
                entry_rank=entry_rank,
                scheme=scheme,
                metadata=metadata,
            )
        )

    def open_inquiry(
        self,
        record_id: RecordId,
        inquiry_id: ArgId,
        *,
        pending_lock_id: ArgId | None = None,
        value: object = None,
        rank: int | float | Fraction | None = None,
        metadata: object = None,
        supersede_bar_id: ArgId | None = None,
        bar_rank: int | float | Fraction | None = None,
        bar_scheme: str = "supersede",
    ) -> IncrementalUpdate:
        return self._apply_structural(
            open_inquiry(
                self.framework,
                record_id,
                inquiry_id,
                pending_lock_id=pending_lock_id,
                value=value,
                rank=rank,
                metadata=metadata,
                supersede_bar_id=supersede_bar_id,
                bar_rank=bar_rank,
                bar_scheme=bar_scheme,
            )
        )

    def confirm_inquiry(
        self,
        record_id: RecordId,
        inquiry_id: ArgId,
        confirm_id: ArgId,
        *,
        value: object = None,
        metadata: object = None,
    ) -> IncrementalUpdate:
        return self._apply_structural(
            confirm_inquiry(
                self.framework,
                record_id,
                inquiry_id,
                confirm_id,
                value=value,
                metadata=metadata,
            )
        )

    def refute_inquiry(
        self, record_id: RecordId, inquiry_id: ArgId, refute_id: ArgId
    ) -> IncrementalUpdate:
        return self._apply_structural(
            refute_inquiry(self.framework, record_id, inquiry_id, refute_id)
        )

    def add_record_gate(
        self, gate: RecordGate, *, reliances: Iterable[ArgId] = ()
    ) -> IncrementalUpdate:
        return self._apply_structural(
            add_record_gate(self.framework, gate, reliances=reliances)
        )

    def add_composite(
        self, gate: CompositeGate, *, reliances: Iterable[ArgId] = ()
    ) -> IncrementalUpdate:
        return self._apply_structural(add_composite(self.framework, gate, reliances=reliances))

    def add_choice_option(
        self,
        hub_id: HubId,
        option_id: ArgId,
        *,
        hub_type: str = "action_choice",
        reliances: Iterable[ArgId] = (),
        template_refs: Mapping[str, ArgId] | None = None,
    ) -> IncrementalUpdate:
        return self._apply_structural(
            add_choice_option(
                self.framework,
                hub_id,
                option_id,
                hub_type=hub_type,
                reliances=reliances,
                template_refs=template_refs,
            )
        )

    def add_hub_gate(
        self, gate: HubGate, target_id: ArgId, *, edge_kind: str = "attack"
    ) -> IncrementalUpdate:
        return self._apply_structural(
            add_hub_gate(self.framework, gate, target_id, edge_kind=edge_kind)
        )

    def annotate_gate(self, gate_id: ArgId, key: object, value: bool) -> IncrementalUpdate:
        return self._apply_structural(annotate_gate(self.framework, gate_id, key, value))

    def apply_move(self, event: MoveEvent) -> IncrementalUpdate:
        if event.kind == "reply":
            p = event.payload
            target = p.get("target_id")
            rels = p.get("reliances", ())
            assert isinstance(rels, Iterable)
            atype = p.get("argument_type")
            trefs = p.get("template_refs")
            return self.add_reply(
                str(p["arg_id"]),
                str(target) if target is not None else None,
                mutual=bool(p.get("mutual", False)),
                reliances=tuple(str(r) for r in rels),
                argument_type=str(atype) if atype is not None else None,
                template_refs=dict(trefs) if isinstance(trefs, Mapping) else None,
            )
        return self._apply_structural(apply_move(self.framework, event))
