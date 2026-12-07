"""Stateful 3-tier SCC-aware incremental evaluator for append-only DeCAF moves.

Tier 1 (intra-tree): Each expanded extended reply tree T_exp (subdividing
internal gate reliances g ->> y into g -> ¬g -> y) is a Contend reply forest
with fixed external inputs (emitter helpers and gate virtual attackers).
Clusters of mutual rebuts form SCCs with at most one exit edge, so each update
clears and recomputes only the visited SCCs along the single condensation path
from the changed node toward the tree root, stopping as soon as the exit member
keeps its label.

Tier 2 (macro-DAG): When a move adds macro-edges or changes a hub-member tree
root, a topologically ordered priority queue propagates changes forward through
the affected downstream cone of Mac(F), pruning unchanged hub/tree interfaces.

Tier 3 (selective conditioning): K_min is recomputed only when a move adds a
macro-edge or moves a hub across the |W(H)| = 1 <-> |W(H)| > 1 boundary.
Otherwise K_min is reused and only cone-overlap connected components whose cone
contains a modified vertex or external boundary input are re-swept, using
Tier-1 SCC-path overlays inside each conditioned world.

The stateless functions in `evaluate.py` remain the pure reference specification
for differential verification.
"""

from __future__ import annotations

import heapq
from collections import deque
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass, replace
from types import MappingProxyType
from typing import Literal

from .errors import DecafError, MoveError
from .evaluate import _choose_subset, _components, _min_conditioning_set
from .moves import EdgeKind, MoveEvent
from .moves import apply_move as _pure_apply_move
from .templates import (
    dependency_value,
    fixed_choice_value,
    hub_state,
    hub_value,
    is_resolution_template,
    option_value,
)
from .types import (
    ArgId,
    AttackEdge,
    Choice,
    DeCAF,
    EvaluationResult,
    Gate,
    Hub,
    HubId,
    HubState,
    HubTemplate,
    Label,
    Reliance,
)
from .validation import Vertex, validate

__all__ = ["IncrementalEvaluator", "IncrementalUpdate"]

_NodeKind = Literal["arg", "gate_rel", "emit_rel", "virtual"]
_Node = tuple[_NodeKind, str]


@dataclass(frozen=True, slots=True)
class IncrementalUpdate:
    """Delta and work counters reported after one admitted move."""

    changed_labels: Mapping[ArgId, Label]
    clusters_visited: int
    macro_vertices_visited: int
    k_min_recomputed: bool
    components_reswept: int
    worlds_evaluated: int

    def __post_init__(self) -> None:
        object.__setattr__(
            self, "changed_labels", MappingProxyType(dict(self.changed_labels))
        )


class _ExpandedTree:
    """Mutable reply-forest index for one expanded extended reply tree T_exp.

    Stores internal nodes (`arg` and `gate_rel`) together with fixed external
    input nodes (`emit_rel` and `virtual`). Supports Contend-style SCC-local
    single-path grounded propagation with mandatory cluster reset and exit-member
    stopping, both in place (Tier 1/2 baseline) and via zero-copy overlay dicts
    (Tier 3 conditioned worlds).
    """

    __slots__ = (
        "arguments",
        "attackers",
        "emit_targets",
        "emitters",
        "fixed",
        "gate_targets",
        "gates",
        "labels",
        "mutual_neighbours",
        "one_way_out",
        "root_arg",
    )

    def __init__(self, root_arg: ArgId) -> None:
        self.root_arg: ArgId = root_arg
        self.arguments: list[ArgId] = []
        self.gates: list[ArgId] = []
        self.emitters: set[HubId] = set()
        self.emit_targets: dict[HubId, list[_Node]] = {}
        self.gate_targets: dict[ArgId, _Node] = {}
        self.attackers: dict[_Node, set[_Node]] = {}
        self.mutual_neighbours: dict[_Node, set[_Node]] = {}
        self.one_way_out: dict[_Node, _Node | None] = {}
        self.labels: dict[_Node, Label] = {}
        self.fixed: dict[_Node, Label] = {}

    def add_internal_node(self, node: _Node, *, is_arg: bool = False) -> None:
        self.attackers[node] = set()
        self.mutual_neighbours[node] = set()
        self.one_way_out[node] = None
        if is_arg:
            self.arguments.append(node[1])

    def add_attack(self, source: _Node, target: _Node, *, mutual: bool = False) -> None:
        self.attackers[target].add(source)
        if mutual:
            self.attackers[source].add(target)
            self.mutual_neighbours[source].add(target)
            self.mutual_neighbours[target].add(source)
        else:
            self.one_way_out[source] = target

    def add_emitter_reliance(self, hub_id: HubId, target_arg: ArgId, helper_label: Label) -> None:
        helper: _Node = ("emit_rel", hub_id)
        target: _Node = ("arg", target_arg)
        self.emitters.add(hub_id)
        self.emit_targets.setdefault(hub_id, []).append(target)
        self.fixed[helper] = helper_label
        self.attackers[target].add(helper)

    def add_gate(
        self,
        gate_id: ArgId,
        target_arg: ArgId,
        edge_kind: EdgeKind,
        virtual_label: Label,
    ) -> None:
        g_node: _Node = ("arg", gate_id)
        t_node: _Node = ("arg", target_arg)
        v_node: _Node = ("virtual", gate_id)
        self.gates.append(gate_id)
        self.gate_targets[gate_id] = g_node
        self.add_internal_node(g_node, is_arg=True)
        self.fixed[v_node] = virtual_label
        self.attackers[g_node].add(v_node)
        if edge_kind == "attack":
            self.add_attack(g_node, t_node, mutual=False)
        else:
            h_node: _Node = ("gate_rel", gate_id)
            self.add_internal_node(h_node, is_arg=False)
            self.add_attack(g_node, h_node, mutual=False)
            self.add_attack(h_node, t_node, mutual=False)

    def cluster_of(self, seed: _Node) -> frozenset[_Node]:
        """Connected component of mutual-rebut neighbours (exact SCC of T_exp)."""
        mnb = self.mutual_neighbours[seed]
        if not mnb:
            return frozenset((seed,))
        cluster: set[_Node] = {seed}
        queue: deque[_Node] = deque(mnb)
        while queue:
            node = queue.popleft()
            if node in cluster:
                continue
            cluster.add(node)
            for nxt in self.mutual_neighbours[node]:
                if nxt not in cluster:
                    queue.append(nxt)
        return frozenset(cluster)

    def exit_edge(self, cluster: frozenset[_Node]) -> tuple[_Node, _Node] | None:
        """Unique one-way exit edge leaving `cluster`, if any."""
        for member in cluster:
            target = self.one_way_out[member]
            if target is not None and target not in cluster:
                return member, target
        return None

    def _evaluate_cluster(
        self,
        cluster: frozenset[_Node],
        fixed_map: Mapping[_Node, Label],
        label_lookup: Mapping[_Node, Label],
        overrides: Mapping[_Node, Label] | None = None,
    ) -> dict[_Node, Label]:
        """Mandatory-reset grounded evaluation of one mutual-rebut SCC."""
        local: dict[_Node, Label | None] = dict.fromkeys(cluster, None)
        pending: dict[_Node, int] = {}
        queue: deque[_Node] = deque()

        for node in cluster:
            decided_out = False
            undec_ext = 0
            for att in self.attackers[node]:
                if att in cluster:
                    continue
                if att in fixed_map:
                    att_lbl = fixed_map[att]
                elif overrides is not None and att in overrides:
                    att_lbl = overrides[att]
                else:
                    att_lbl = label_lookup[att]
                if att_lbl is Label.IN:
                    decided_out = True
                    break
                if att_lbl is Label.UNDEC:
                    undec_ext += 1
            if decided_out:
                local[node] = Label.OUT
                pending[node] = 0
                queue.append(node)
                continue
            count = len(self.mutual_neighbours[node]) + undec_ext
            pending[node] = count
            if count == 0:
                local[node] = Label.IN
                queue.append(node)

        while queue:
            node = queue.popleft()
            node_in = local[node] is Label.IN
            for nb in self.mutual_neighbours[node]:
                if local[nb] is not None:
                    continue
                if node_in:
                    local[nb] = Label.OUT
                    queue.append(nb)
                else:
                    pending[nb] -= 1
                    if pending[nb] == 0:
                        local[nb] = Label.IN
                        queue.append(nb)

        return {
            node: (lbl if lbl is not None else Label.UNDEC) for node, lbl in local.items()
        }

    def propagate_in_place(self, seed: _Node) -> tuple[dict[ArgId, Label], int]:
        """Contend single-path SCC propagation on live `self.labels`."""
        changed_args: dict[ArgId, Label] = {}
        visited = 0
        frontier = self.cluster_of(seed)
        while True:
            visited += 1
            local = self._evaluate_cluster(frontier, self.fixed, self.labels)
            changed_nodes: set[_Node] = set()
            for node, lbl in local.items():
                if self.labels.get(node) is not lbl:
                    self.labels[node] = lbl
                    changed_nodes.add(node)
                    if node[0] == "arg":
                        changed_args[node[1]] = lbl
            edge = self.exit_edge(frontier)
            if edge is None or edge[0] not in changed_nodes:
                break
            frontier = self.cluster_of(edge[1])
        return changed_args, visited

    def evaluate_with_fixed_overlay(
        self, new_fixed: Mapping[_Node, Label]
    ) -> tuple[dict[ArgId, Label], int]:
        """Compute exact argument labels under `new_fixed` via SCC-path overlays.

        Applies each changed external input sequentially so every intermediate
        overlay state stays exact by Contend's single-path theorem; untouched
        nodes outside the visited SCC paths are never copied or recomputed.
        """
        changed_inputs = [
            inp for inp, lbl in new_fixed.items() if self.fixed.get(inp) is not lbl
        ]
        if not changed_inputs:
            return {}, 0

        cur_fixed = dict(self.fixed)
        overrides: dict[_Node, Label] = {}
        visited = 0
        for inp in changed_inputs:
            cur_fixed[inp] = new_fixed[inp]
            targets: tuple[_Node, ...]
            if inp[0] == "virtual":
                targets = (self.gate_targets[inp[1]],)
            else:
                targets = tuple(self.emit_targets.get(inp[1], ()))
            for seed in targets:
                frontier = self.cluster_of(seed)
                while True:
                    visited += 1
                    local = self._evaluate_cluster(
                        frontier, cur_fixed, self.labels, overrides
                    )
                    changed_nodes: set[_Node] = set()
                    for node, lbl in local.items():
                        prev = overrides.get(node, self.labels[node])
                        if prev is not lbl:
                            overrides[node] = lbl
                            changed_nodes.add(node)
                    edge = self.exit_edge(frontier)
                    if edge is None or edge[0] not in changed_nodes:
                        break
                    frontier = self.cluster_of(edge[1])

        arg_overrides = {
            node[1]: lbl
            for node, lbl in overrides.items()
            if node[0] == "arg" and lbl is not self.labels[node]
        }
        return arg_overrides, visited


def _merge_dict(
    output: dict[str, Label],
    base: Mapping[str, Label],
    keys: Iterable[str],
    run_override: Mapping[str, Label],
    first: bool,
) -> None:
    if first:
        for key in keys:
            output[key] = run_override.get(key, base[key])
        return
    for key in keys:
        val = run_override.get(key, base[key])
        if output[key] is not val:
            output[key] = Label.UNDEC


class IncrementalEvaluator:
    """Stateful 3-tier SCC-aware incremental evaluator for append-only DeCAF logs.

    Maintains expanded extended reply trees, macro-graph topology, per-hub
    baseline state, K_min, and per-component conditioned caches. Every admitted
    move produces an `EvaluationResult` identical to stateless
    `evaluate_conditioned(framework, max_worlds=max_worlds)`.
    """

    def __init__(
        self,
        framework: DeCAF | None = None,
        *,
        max_worlds: int | None = None,
    ) -> None:
        if max_worlds is not None and (type(max_worlds) is not int or max_worlds < 0):
            raise DecafError("max_worlds must be a non-negative integer or None")
        self._max_worlds = max_worlds
        self._framework: DeCAF | None = DeCAF()
        self._mut_arguments: set[ArgId] = set()
        self._mut_attacks: list[AttackEdge] = []
        self._mut_hubs: list[Hub] = []
        self._mut_gates: list[Gate] = []
        self._mut_reliances: list[Reliance] = []
        self._mut_arg_types: dict[ArgId, str] = {}
        # Structural indices
        self._trees: dict[ArgId, _ExpandedTree] = {}
        self._tree_of: dict[ArgId, ArgId] = {}
        self._hubs: dict[HubId, Hub] = {}
        self._gates: dict[ArgId, Gate] = {}
        self._membership: dict[ArgId, HubId] = {}
        self._tree_member_hub: dict[ArgId, HubId] = {}
        self._dep_side: set[Vertex] = set()
        self._outgoing: dict[Vertex, list[Vertex]] = {}
        self._topo_order: list[Vertex] = []
        self._topo_rank: dict[Vertex, int] = {}
        # Baseline (per-hub) live state
        self._base_labels: dict[ArgId, Label] = {}
        self._base_emitters: dict[HubId, Label] = {}
        self._base_values: dict[ArgId, Label] = {}
        self._base_hub_states: dict[HubId, HubState] = {}
        # Tier-3 conditioning cache
        self._k_min: frozenset[HubId] = frozenset()
        self._used_hubs: frozenset[HubId] = frozenset()
        self._omitted_vertices: frozenset[Vertex] = frozenset()
        self._comp_hubs: list[tuple[HubId, ...]] = []
        self._comp_cones: list[frozenset[Vertex]] = []
        self._comp_results: list[
            tuple[dict[ArgId, Label], dict[HubId, Label], dict[ArgId, Label], int]
        ] = []
        self._comp_worlds: list[
            list[tuple[dict[HubId, Choice], dict[HubId, Label], dict[HubId, HubState]]]
        ] = []
        self._tree_cond_overrides: dict[ArgId, set[ArgId]] = {}
        self._vertex_to_comp: dict[Vertex, int] = {}
        # Merged conditioned outputs
        self._cond_labels: dict[ArgId, Label] = {}
        self._cond_emitters: dict[HubId, Label] = {}
        self._cond_values: dict[ArgId, Label] = {}
        self._world_count: int = 0

        if framework is not None and (framework.arguments or framework.hubs):
            self._hydrate(framework)

    def _sync_mutable_from_framework(self, fw: DeCAF) -> None:
        self._framework = fw
        self._mut_arguments = set(fw.arguments)
        self._mut_attacks = list(fw.attacks)
        self._mut_hubs = list(fw.hubs)
        self._mut_gates = list(fw.gates)
        self._mut_reliances = list(fw.reliances)
        self._mut_arg_types = dict(fw.argument_types)

    @property
    def framework(self) -> DeCAF:
        if self._framework is None:
            self._framework = DeCAF(
                arguments=frozenset(self._mut_arguments),
                attacks=tuple(self._mut_attacks),
                hubs=tuple(self._mut_hubs),
                gates=tuple(self._mut_gates),
                reliances=tuple(self._mut_reliances),
                argument_types=dict(self._mut_arg_types),
            )
        return self._framework

    @property
    def max_worlds(self) -> int | None:
        return self._max_worlds

    # ------------------------------------------------------------------
    # Cold hydration from an existing DeCAF
    # ------------------------------------------------------------------

    def _hydrate(self, framework: DeCAF) -> None:
        graph = validate(framework)
        self._sync_mutable_from_framework(framework)
        self._hubs = dict(graph.hubs)
        self._gates = dict(graph.gates)
        self._tree_of = dict(graph.tree_of)
        self._dep_side = set(graph.dependency_side)
        self._outgoing = {v: list(targets) for v, targets in graph.outgoing.items()}
        self._topo_order = list(graph.topological_order)
        self._topo_rank = {v: i for i, v in enumerate(self._topo_order)}
        self._membership.clear()
        self._tree_member_hub.clear()
        for hub in framework.hubs:
            for opt in hub.options:
                self._membership[opt] = hub.id
                self._tree_member_hub[self._tree_of[opt]] = hub.id
            if hub.exhaustiveness is not None:
                self._membership[hub.exhaustiveness] = hub.id
                self._tree_member_hub[self._tree_of[hub.exhaustiveness]] = hub.id

        # Build expanded trees
        self._trees = {}
        for root_id, args in graph.trees.items():
            tree = _ExpandedTree(root_id)
            for arg in args:
                tree.add_internal_node(("arg", arg), is_arg=True)
            self._trees[root_id] = tree
        for edge in framework.attacks:
            if edge.mutual and edge.source > edge.target:
                continue
            tree = self._trees[self._tree_of[edge.source]]
            tree.add_attack(("arg", edge.source), ("arg", edge.target), mutual=edge.mutual)
        for gate in framework.gates:
            tree = self._trees[self._tree_of[gate.id]]
            tree.gates.append(gate.id)
            g_node: _Node = ("arg", gate.id)
            v_node: _Node = ("virtual", gate.id)
            tree.gate_targets[gate.id] = g_node
            tree.fixed[v_node] = Label.UNDEC
            tree.attackers[g_node].add(v_node)
        for link in framework.reliances:
            tree = self._trees[self._tree_of[link.target]]
            if link.source in self._gates:
                h_node: _Node = ("gate_rel", link.source)
                tree.add_internal_node(h_node, is_arg=False)
                tree.add_attack(("arg", link.source), h_node, mutual=False)
                tree.add_attack(h_node, ("arg", link.target), mutual=False)
            else:
                tree.add_emitter_reliance(link.source, link.target, Label.UNDEC)

        # Evaluate full baseline along topological order
        self._base_labels.clear()
        self._base_emitters.clear()
        self._base_values.clear()
        self._base_hub_states.clear()
        for vertex in self._topo_order:
            self._eval_baseline_vertex_full(vertex)
        self._rebuild_all_conditioning()

    def _eval_baseline_vertex_full(self, vertex: Vertex) -> None:
        kind, name = vertex
        if kind == "hub":
            self._update_baseline_hub(name)
            return
        tree = self._trees[name]
        for h_id in tree.emitters:
            tree.fixed[("emit_rel", h_id)] = self._base_emitters[h_id].complement()
        for g_id in tree.gates:
            val = self._compute_gate_value(
                g_id, self._base_hub_states, self._base_emitters, None
            )
            self._base_values[g_id] = val
            tree.fixed[("virtual", g_id)] = val.complement()
        self._cold_ground_tree(tree)
        for arg in tree.arguments:
            self._base_labels[arg] = tree.labels[("arg", arg)]

    def _cold_ground_tree(self, tree: _ExpandedTree) -> None:
        """SCC-topological cold evaluation of one `_ExpandedTree`."""
        visited: set[_Node] = set()
        clusters: list[frozenset[_Node]] = []
        cluster_of_node: dict[_Node, frozenset[_Node]] = {}
        for node in tree.attackers:
            if node in visited:
                continue
            cl = tree.cluster_of(node)
            visited.update(cl)
            clusters.append(cl)
            for member in cl:
                cluster_of_node[member] = cl
        indeg: dict[frozenset[_Node], int] = dict.fromkeys(clusters, 0)
        parent: dict[frozenset[_Node], frozenset[_Node] | None] = {}
        for cl in clusters:
            edge = tree.exit_edge(cl)
            if edge is None:
                parent[cl] = None
            else:
                p = cluster_of_node[edge[1]]
                parent[cl] = p
                indeg[p] += 1
        ready = deque(cl for cl, d in indeg.items() if d == 0)
        tree.labels.clear()
        while ready:
            cl = ready.popleft()
            tree.labels.update(tree._evaluate_cluster(cl, tree.fixed, tree.labels))
            parent_cl = parent[cl]
            if parent_cl is not None:
                indeg[parent_cl] -= 1
                if indeg[parent_cl] == 0:
                    ready.append(parent_cl)

    # ------------------------------------------------------------------
    # Public transaction methods (mirror moves.py)
    # ------------------------------------------------------------------

    def add_reply(
        self,
        arg_id: str,
        target_id: str | None = None,
        *,
        mutual: bool = False,
        reliances: Iterable[str] = (),
        new_1hubs: Iterable[Hub] = (),
        arg_type: str | None = None,
    ) -> IncrementalUpdate:
        rel_tuple = tuple(reliances)
        hub_tuple = tuple(new_1hubs)
        if not rel_tuple and not hub_tuple:
            return self._apply_simple_reply(
                arg_id, target_id, mutual=mutual, arg_type=arg_type
            )
        return self.apply_move(
            MoveEvent(
                "reply",
                arg_id,
                target_id=target_id,
                mutual=mutual,
                reliances=rel_tuple,
                new_1hubs=hub_tuple,
                arg_type=arg_type,
            )
        )

    def add_dependency(self, hub_id: str, arg_id: str, hub_type: str) -> IncrementalUpdate:
        return self.apply_move(
            MoveEvent("dependency", arg_id, hub_id=hub_id, hub_type=hub_type)
        )

    def add_rival(
        self,
        hub_id: str,
        arg_id: str,
        beta_value: bool,
        *,
        hub_type: str | None = None,
        exhaustiveness_id: str | None = None,
    ) -> IncrementalUpdate:
        return self.apply_move(
            MoveEvent(
                "rival",
                arg_id,
                hub_id=hub_id,
                beta_value=beta_value,
                hub_type=hub_type,
                exhaustiveness_id=exhaustiveness_id,
            )
        )

    def add_option(
        self,
        hub_id: str,
        arg_id: str,
        *,
        hub_type: str | None = None,
        exhaustiveness_id: str | None = None,
    ) -> IncrementalUpdate:
        return self.apply_move(
            MoveEvent(
                "option",
                arg_id,
                hub_id=hub_id,
                hub_type=hub_type,
                exhaustiveness_id=exhaustiveness_id,
            )
        )

    def add_gate(
        self, gate_id: str, target_id: str, edge_kind: EdgeKind, spec: Gate
    ) -> IncrementalUpdate:
        return self.apply_move(
            MoveEvent("gate", gate_id, target_id=target_id, edge_kind=edge_kind, spec=spec)
        )

    def annotate_gate(
        self, gate_id: str, option_id: str, value: str | bool
    ) -> IncrementalUpdate:
        return self.apply_move(
            MoveEvent(
                "annotate",
                gate_id,
                option_id=option_id,
                annotation_value=value,
            )
        )

    def apply_move(self, event: MoveEvent) -> IncrementalUpdate:
        """Apply one Definition 5 move incrementally; rejected moves mutate nothing."""
        if (
            event.kind == "reply"
            and not event.reliances
            and not event.new_1hubs
        ):
            return self._apply_simple_reply(
                event.arg_id,
                event.target_id,
                mutual=event.mutual,
                arg_type=event.arg_type,
            )

        # Fast-path structural moves with targeted incremental admission & update
        if event.kind == "dependency":
            return self._apply_dependency(event)
        if event.kind == "option":
            return self._apply_option(event)
        if event.kind == "rival":
            return self._apply_rival(event)
        if event.kind == "gate":
            return self._apply_gate(event)
        if event.kind == "annotate":
            return self._apply_annotate(event)
        if event.kind == "reply":
            return self._apply_reply_with_reliances(event)
        raise MoveError(f"unknown move kind: {event.kind!r}")

    # ------------------------------------------------------------------
    # O(1)-admission Tier-1 fast path: simple reply or fresh root
    # ------------------------------------------------------------------

    def _apply_simple_reply(
        self,
        arg_id: str,
        target_id: str | None,
        *,
        mutual: bool,
        arg_type: str | None,
    ) -> IncrementalUpdate:
        if not arg_id or arg_id in self._tree_of:
            raise MoveError(f"argument id must be fresh and nonempty: {arg_id!r}")
        if target_id is None:
            if mutual:
                raise MoveError("a mutual reply needs an earlier target")
        else:
            if target_id not in self._tree_of:
                raise MoveError(f"target must be an earlier argument: {target_id!r}")
            if mutual and target_id in self._gates:
                raise MoveError("Channel law: a gate cannot make a mutual attack")

        # Record into mutable buffers in O(1) (DeCAF snapshot materialized lazily)
        self._framework = None
        self._mut_arguments.add(arg_id)
        if target_id is not None:
            self._mut_attacks.append(AttackEdge(arg_id, target_id, mutual))
            if mutual:
                self._mut_attacks.append(AttackEdge(target_id, arg_id, True))
        if arg_type is not None:
            self._mut_arg_types[arg_id] = arg_type

        # Fresh isolated root on Reply Forest Side: O(1) total work!
        if target_id is None:
            tree = _ExpandedTree(arg_id)
            node: _Node = ("arg", arg_id)
            tree.add_internal_node(node, is_arg=True)
            tree.labels[node] = Label.IN
            self._trees[arg_id] = tree
            self._tree_of[arg_id] = arg_id
            v: Vertex = ("tree", arg_id)
            self._outgoing[v] = []
            self._topo_rank[v] = len(self._topo_order)
            self._topo_order.append(v)
            self._base_labels[arg_id] = Label.IN
            self._cond_labels[arg_id] = Label.IN
            return IncrementalUpdate(
                changed_labels={arg_id: Label.IN},
                clusters_visited=1,
                macro_vertices_visited=0,
                k_min_recomputed=False,
                components_reswept=0,
                worlds_evaluated=0,
            )

        # Reply into an existing extended reply tree (O(1) admission + Tier-1 SCC walk)
        root_id = self._tree_of[target_id]
        tree = self._trees[root_id]
        self._tree_of[arg_id] = root_id
        a_node: _Node = ("arg", arg_id)
        t_node: _Node = ("arg", target_id)
        tree.add_internal_node(a_node, is_arg=True)
        tree.add_attack(a_node, t_node, mutual=mutual)

        base_delta, clusters_visited = tree.propagate_in_place(a_node)
        self._base_labels.update(base_delta)

        # Check whether any hub member in this tree changed label
        tree_vertex: Vertex = ("tree", root_id)
        member_hub = self._tree_member_hub.get(root_id)
        member_changed = False
        if member_hub is not None:
            hub = self._hubs[member_hub]
            for m in (*hub.options, *((hub.exhaustiveness,) if hub.exhaustiveness else ())):
                if m in base_delta:
                    member_changed = True
                    break

        if not member_changed:
            # Zero macro-DAG propagation needed!
            if tree_vertex not in self._vertex_to_comp:
                # Completely outside Cone(K_min): conditioned labels == baseline!
                self._cond_labels.update(base_delta)
                return IncrementalUpdate(
                    changed_labels=base_delta,
                    clusters_visited=clusters_visited,
                    macro_vertices_visited=0,
                    k_min_recomputed=False,
                    components_reswept=0,
                    worlds_evaluated=0,
                )
            comp_idx = self._vertex_to_comp[tree_vertex]
            if member_hub is None:
                # Sink tree in Cone(C): sweep ONLY this tree under cached component worlds!
                cond_delta, worlds, extra_clusters = self._resweep_sink_trees(
                    comp_idx, {root_id}, base_delta, (arg_id,)
                )
            else:
                # Hub-feeding tree inside Cone(C): re-sweep component C.
                cond_delta, worlds, extra_clusters = self._resweep_components({comp_idx})
            if arg_id not in cond_delta:
                cond_delta[arg_id] = self._cond_labels[arg_id]
            return IncrementalUpdate(
                changed_labels=cond_delta,
                clusters_visited=clusters_visited + extra_clusters,
                macro_vertices_visited=0,
                k_min_recomputed=False,
                components_reswept=1,
                worlds_evaluated=worlds,
            )

        # Hub member changed: run Tier-2 macro-DAG propagation from `member_hub`
        assert member_hub is not None
        return self._finish_after_tier1(
            changed_trees={root_id},
            seed_hubs={member_hub},
            base_delta=base_delta,
            clusters_visited=clusters_visited,
            macro_edges_added=(),
            new_args=(arg_id,),
        )

    # ------------------------------------------------------------------
    # Structural moves (Dependency, Option, Rival, Gate, Annotate, Reply+Rel)
    # ------------------------------------------------------------------

    def _apply_dependency(self, event: MoveEvent) -> IncrementalUpdate:
        hub_id, arg_id, hub_type = event.hub_id, event.arg_id, event.hub_type
        if not hub_id or hub_id in self._hubs:
            raise MoveError(f"hub id must be fresh and nonempty: {hub_id!r}")
        if not hub_type:
            raise MoveError("dependency requires hub_type")
        if not arg_id or arg_id in self._tree_of:
            raise MoveError(f"argument id must be fresh and nonempty: {arg_id!r}")
        hub = Hub(hub_id, (arg_id,), hub_type, beta={arg_id: True})
        self._framework = None
        self._mut_arguments.add(arg_id)
        self._mut_hubs.append(hub)
        self._mut_arg_types[arg_id] = hub_type
        self._register_new_singleton_hub(hub, is_dep=True)
        return IncrementalUpdate(
            changed_labels={arg_id: Label.IN},
            clusters_visited=1,
            macro_vertices_visited=1,
            k_min_recomputed=False,
            components_reswept=0,
            worlds_evaluated=0,
        )

    def _register_new_singleton_hub(self, hub: Hub, *, is_dep: bool) -> None:
        (arg_id,) = hub.options
        tree = _ExpandedTree(arg_id)
        node: _Node = ("arg", arg_id)
        tree.add_internal_node(node, is_arg=True)
        tree.labels[node] = Label.IN
        self._trees[arg_id] = tree
        self._tree_of[arg_id] = arg_id
        self._hubs[hub.id] = hub
        self._membership[arg_id] = hub.id
        self._tree_member_hub[arg_id] = hub.id

        tv: Vertex = ("tree", arg_id)
        hv: Vertex = ("hub", hub.id)
        self._outgoing[tv] = [hv]
        self._outgoing[hv] = []
        if is_dep:
            self._dep_side.add(tv)
            self._dep_side.add(hv)
        self._topo_rank[tv] = len(self._topo_order)
        self._topo_order.append(tv)
        self._topo_rank[hv] = len(self._topo_order)
        self._topo_order.append(hv)

        self._base_labels[arg_id] = Label.IN
        self._cond_labels[arg_id] = Label.IN
        self._base_hub_states[hub.id] = hub_state(hub, self._base_labels)
        if hub.beta is not None:
            self._base_emitters[hub.id] = Label.IN
            self._cond_emitters[hub.id] = Label.IN

    def _apply_option(self, event: MoveEvent) -> IncrementalUpdate:
        hub_id, arg_id = event.hub_id, event.arg_id
        if not hub_id:
            raise MoveError("option requires hub_id")
        if hub_id not in self._hubs:
            if not event.hub_type or event.exhaustiveness_id is not None:
                raise MoveError(
                    "a first option needs a hub type and cannot create exhaustiveness"
                )
            if not arg_id or arg_id in self._tree_of:
                raise MoveError(f"argument id must be fresh and nonempty: {arg_id!r}")
            hub = Hub(hub_id, (arg_id,), event.hub_type)
            self._framework = None
            self._mut_arguments.add(arg_id)
            self._mut_hubs.append(hub)
            self._mut_arg_types[arg_id] = event.hub_type
            self._register_new_singleton_hub(hub, is_dep=False)
            return IncrementalUpdate(
                changed_labels={arg_id: Label.IN},
                clusters_visited=1,
                macro_vertices_visited=1,
                k_min_recomputed=False,
                components_reswept=0,
                worlds_evaluated=0,
            )
        hub = self._hubs[hub_id]
        if hub.is_dependency:
            raise MoveError("append a dependency option with the rival move")
        return self._append_hub_member(hub, event, beta_value=None)

    def _apply_rival(self, event: MoveEvent) -> IncrementalUpdate:
        hub_id = event.hub_id
        hub = self._hubs.get(hub_id or "")
        if hub is None or not hub.is_dependency:
            raise MoveError(f"rival requires an existing dependency hub: {hub_id!r}")
        return self._append_hub_member(hub, event, beta_value=event.beta_value)

    def _append_hub_member(
        self, hub: Hub, event: MoveEvent, *, beta_value: bool | None
    ) -> IncrementalUpdate:
        arg_id = event.arg_id
        if not arg_id or arg_id in self._tree_of:
            raise MoveError(f"argument id must be fresh and nonempty: {arg_id!r}")
        if event.hub_type is not None and event.hub_type != hub.hub_type:
            raise MoveError(f"argument type must match hub {hub.id!r}")
        epsilon = hub.exhaustiveness
        new_eps: ArgId | None = None
        if len(hub.options) == 1:
            epsilon = f"ε:{hub.id}" if event.exhaustiveness_id is None else event.exhaustiveness_id
            if not epsilon or epsilon in self._tree_of or epsilon == arg_id:
                raise MoveError("option and exhaustiveness ids must be fresh and distinct")
            new_eps = epsilon
        elif event.exhaustiveness_id is not None:
            raise MoveError("exhaustiveness is created when the second option arrives")
        beta = hub.beta
        if beta is not None:
            if type(beta_value) is not bool:
                raise MoveError("a rival must declare a Boolean value")
            beta = {**beta, arg_id: beta_value}

        updated = replace(hub, options=(*hub.options, arg_id), exhaustiveness=epsilon, beta=beta)
        self._framework = None
        self._mut_arguments.add(arg_id)
        if new_eps is not None:
            self._mut_arguments.add(new_eps)
        self._mut_hubs = [updated if old.id == hub.id else old for old in self._mut_hubs]
        self._mut_arg_types[arg_id] = hub.hub_type
        self._hubs[hub.id] = updated

        hv: Vertex = ("hub", hub.id)
        is_dep = updated.is_dependency
        added_roots: list[ArgId] = [arg_id]
        if new_eps is not None:
            added_roots.append(new_eps)
        added_edges: list[tuple[Vertex, Vertex]] = []
        for root_id in added_roots:
            tree = _ExpandedTree(root_id)
            node: _Node = ("arg", root_id)
            tree.add_internal_node(node, is_arg=True)
            tree.labels[node] = Label.IN
            self._trees[root_id] = tree
            self._tree_of[root_id] = root_id
            self._membership[root_id] = hub.id
            self._tree_member_hub[root_id] = hub.id
            tv: Vertex = ("tree", root_id)
            self._outgoing[tv] = [hv]
            added_edges.append((tv, hv))
            if is_dep:
                self._dep_side.add(tv)
            self._base_labels[root_id] = Label.IN
            self._cond_labels[root_id] = Label.IN

        # Insert new source trees right before `hv` in topological order
        pos = self._topo_rank[hv]
        new_vertices: list[Vertex] = [("tree", r) for r in added_roots]
        self._topo_order[pos:pos] = new_vertices
        for idx in range(pos, len(self._topo_order)):
            self._topo_rank[self._topo_order[idx]] = idx

        return self._finish_after_tier1(
            changed_trees=set(),
            seed_hubs={hub.id},
            base_delta=dict.fromkeys(added_roots, Label.IN),
            clusters_visited=len(added_roots),
            macro_edges_added=tuple(added_edges),
            new_args=tuple(added_roots),
        )

    def _apply_gate(self, event: MoveEvent) -> IncrementalUpdate:
        gate_id, target_id, edge_kind, spec = (
            event.arg_id,
            event.target_id,
            event.edge_kind,
            event.spec,
        )
        if target_id is None or edge_kind is None or spec is None:
            raise MoveError("gate move requires target_id, edge_kind, and spec")
        # Validate via stateless admission before mutating (keeps rejected moves atomic)
        candidate = _pure_apply_move(self.framework, event)
        root_id = self._tree_of[target_id]
        tree_v: Vertex = ("tree", root_id)

        # Commit structural change
        self._sync_mutable_from_framework(candidate)
        self._gates[gate_id] = spec
        self._tree_of[gate_id] = root_id
        # Add incoming macro-edges to `tree_v`
        added_edges: list[tuple[Vertex, Vertex]] = []
        if spec.source_hub is not None:
            src_v: Vertex = ("hub", spec.source_hub)
            self._outgoing[src_v].append(tree_v)
            added_edges.append((src_v, tree_v))
            for val in spec.beta.values():
                if isinstance(val, str):
                    val_v: Vertex = ("hub", val)
                    self._outgoing[val_v].append(tree_v)
                    added_edges.append((val_v, tree_v))
        else:
            for dep in spec.dependencies:
                dep_v: Vertex = ("hub", dep)
                self._outgoing[dep_v].append(tree_v)
                added_edges.append((dep_v, tree_v))
        self._refresh_topo_order()

        # Add gate into `_ExpandedTree` and run Tier-1 SCC propagation
        tree = self._trees[root_id]
        g_val = self._compute_gate_value(
            gate_id, self._base_hub_states, self._base_emitters, None
        )
        self._base_values[gate_id] = g_val
        tree.add_gate(gate_id, target_id, edge_kind, g_val.complement())
        base_delta, clusters_visited = tree.propagate_in_place(("arg", gate_id))
        self._base_labels.update(base_delta)
        self._cond_values[gate_id] = g_val

        seed_hubs: set[HubId] = set()
        member_hub = self._tree_member_hub.get(root_id)
        if member_hub is not None:
            seed_hubs.add(member_hub)
        return self._finish_after_tier1(
            changed_trees={root_id},
            seed_hubs=seed_hubs,
            base_delta=base_delta,
            clusters_visited=clusters_visited,
            macro_edges_added=tuple(added_edges),
            new_args=(gate_id,),
        )

    def _apply_annotate(self, event: MoveEvent) -> IncrementalUpdate:
        gate_id, option_id, ann_val = (
            event.arg_id,
            event.option_id,
            event.annotation_value,
        )
        if option_id is None or ann_val is None:
            raise MoveError("annotate requires option_id and annotation_value")
        candidate = _pure_apply_move(self.framework, event)
        self._sync_mutable_from_framework(candidate)
        old_gate = self._gates[gate_id]
        updated_gate = replace(old_gate, beta={**old_gate.beta, option_id: ann_val})
        self._gates[gate_id] = updated_gate

        root_id = self._tree_of[gate_id]
        tree_v: Vertex = ("tree", root_id)
        added_edges: list[tuple[Vertex, Vertex]] = []
        if isinstance(ann_val, str):
            ann_v: Vertex = ("hub", ann_val)
            self._outgoing[ann_v].append(tree_v)
            added_edges.append((ann_v, tree_v))
            self._refresh_topo_order()

        # Re-evaluate gate template value and Tier-1 propagate if changed
        tree = self._trees[root_id]
        old_val = self._base_values[gate_id]
        new_val = self._compute_gate_value(
            gate_id, self._base_hub_states, self._base_emitters, None
        )
        self._base_values[gate_id] = new_val
        base_delta: dict[ArgId, Label] = {}
        clusters_visited = 0
        if new_val is not old_val:
            tree.fixed[("virtual", gate_id)] = new_val.complement()
            base_delta, clusters_visited = tree.propagate_in_place(("arg", gate_id))
            self._base_labels.update(base_delta)
        seed_hubs: set[HubId] = set()
        member_hub = self._tree_member_hub.get(root_id)
        if member_hub is not None and base_delta:
            seed_hubs.add(member_hub)
        return self._finish_after_tier1(
            changed_trees={root_id},
            seed_hubs=seed_hubs,
            base_delta=base_delta,
            clusters_visited=clusters_visited,
            macro_edges_added=tuple(added_edges),
            new_args=(),
        )

    def _apply_reply_with_reliances(self, event: MoveEvent) -> IncrementalUpdate:
        candidate = _pure_apply_move(self.framework, event)
        self._sync_mutable_from_framework(candidate)
        new_args: list[ArgId] = []
        for hub in event.new_1hubs:
            self._register_new_singleton_hub(hub, is_dep=True)
            new_args.extend(hub.options)

        arg_id = event.arg_id
        target_id = event.target_id
        new_args.append(arg_id)
        if target_id is None:
            tree = _ExpandedTree(arg_id)
            tree.add_internal_node(("arg", arg_id), is_arg=True)
            self._trees[arg_id] = tree
            self._tree_of[arg_id] = arg_id
            tv: Vertex = ("tree", arg_id)
            self._outgoing[tv] = []
            self._topo_rank[tv] = len(self._topo_order)
            self._topo_order.append(tv)
            root_id = arg_id
        else:
            root_id = self._tree_of[target_id]
            tree = self._trees[root_id]
            self._tree_of[arg_id] = root_id
            tree.add_internal_node(("arg", arg_id), is_arg=True)
            tree.add_attack(("arg", arg_id), ("arg", target_id), mutual=event.mutual)

        tv = ("tree", root_id)
        added_edges: list[tuple[Vertex, Vertex]] = []
        for src in event.reliances:
            src_v: Vertex = ("hub", src)
            self._outgoing[src_v].append(tv)
            added_edges.append((src_v, tv))
            tree.add_emitter_reliance(src, arg_id, self._base_emitters[src].complement())
        if event.reliances:
            self._refresh_topo_order()

        base_delta, clusters_visited = tree.propagate_in_place(("arg", arg_id))
        self._base_labels.update(base_delta)
        for a in new_args:
            if a not in base_delta:
                base_delta[a] = self._base_labels[a]

        seed_hubs: set[HubId] = set()
        member_hub = self._tree_member_hub.get(root_id)
        if member_hub is not None:
            seed_hubs.add(member_hub)
        return self._finish_after_tier1(
            changed_trees={root_id},
            seed_hubs=seed_hubs,
            base_delta=base_delta,
            clusters_visited=clusters_visited,
            macro_edges_added=tuple(added_edges),
            new_args=tuple(new_args),
        )

    # ------------------------------------------------------------------
    # Tier 2 (Macro-DAG propagation) & Tier 3 (Selective K_min / sweeps)
    # ------------------------------------------------------------------

    def _refresh_topo_order(self) -> None:
        indeg: dict[Vertex, int] = dict.fromkeys(self._outgoing, 0)
        for targets in self._outgoing.values():
            for t in targets:
                indeg[t] += 1
        ready = deque(v for v, d in indeg.items() if d == 0)
        order: list[Vertex] = []
        while ready:
            v = ready.popleft()
            order.append(v)
            for t in self._outgoing[v]:
                indeg[t] -= 1
                if indeg[t] == 0:
                    ready.append(t)
        self._topo_order = order
        self._topo_rank = {v: i for i, v in enumerate(order)}

    def _update_baseline_hub(self, hub_id: HubId) -> tuple[bool, bool, bool]:
        """Recompute baseline HubState & emitter; return (changed, domain_crossed, width_changed)."""
        hub = self._hubs[hub_id]
        old_state = self._base_hub_states.get(hub_id)
        old_emit = self._base_emitters.get(hub_id)
        new_state = hub_state(hub, self._base_labels)
        self._base_hub_states[hub_id] = new_state
        new_emit: Label | None = None
        if hub.beta is not None:
            values = {
                arg: option_value(hub.beta[arg], self._base_emitters)
                for arg in new_state.survivors
            }
            new_emit = hub_value(HubTemplate.ALL, new_state, values)
            self._base_emitters[hub_id] = new_emit
        interface_changed = (old_state != new_state) or (old_emit is not new_emit)
        old_multi = old_state is not None and len(old_state.worlds) > 1
        new_multi = len(new_state.worlds) > 1
        domain_crossed = old_multi != new_multi
        width_changed = old_state is None or len(old_state.worlds) != len(new_state.worlds)
        return interface_changed, domain_crossed, width_changed

    def _compute_gate_value(
        self,
        gate_id: ArgId,
        hub_states: Mapping[HubId, HubState],
        emitters: Mapping[HubId, Label],
        choices: Mapping[HubId, Choice] | None,
    ) -> Label:
        gate = self._gates[gate_id]
        template = gate.template
        if not isinstance(template, HubTemplate):
            inputs = {h_id: emitters[h_id] for h_id in gate.dependencies}
            return dependency_value(gate, inputs)
        source = gate.source_hub
        assert source is not None
        if choices is not None and source in choices and is_resolution_template(template):
            choice = choices[source]
            value = (
                Label.UNDEC
                if choice is None
                else option_value(gate.beta.get(choice), emitters)
            )
            return fixed_choice_value(template, choice, value)
        current = hub_states[source]
        values = {
            arg: option_value(gate.beta.get(arg), emitters) for arg in current.survivors
        }
        return hub_value(template, current, values)

    def _finish_after_tier1(
        self,
        *,
        changed_trees: set[ArgId],
        seed_hubs: set[HubId],
        base_delta: dict[ArgId, Label],
        clusters_visited: int,
        macro_edges_added: tuple[tuple[Vertex, Vertex], ...],
        new_args: tuple[ArgId, ...],
    ) -> IncrementalUpdate:
        # Snapshot previous conditioned labels for accurate final delta reporting
        prev_cond = {a: self._cond_labels[a] for a in base_delta if a in self._cond_labels}
        for a in new_args:
            self._cond_labels.setdefault(a, self._base_labels[a])

        # Tier 2: Topologically ordered dirty queue over Mac(F)
        heap: list[tuple[int, Vertex]] = []
        in_queue: set[Vertex] = set()
        for h_id in seed_hubs:
            v: Vertex = ("hub", h_id)
            heapq.heappush(heap, (self._topo_rank[v], v))
            in_queue.add(v)

        macro_visited = 0
        domain_crossed = False
        width_changed = False
        touched_vertices: set[Vertex] = {("tree", r) for r in changed_trees}

        while heap:
            _, vertex = heapq.heappop(heap)
            in_queue.discard(vertex)
            macro_visited += 1
            touched_vertices.add(vertex)
            kind, name = vertex
            if kind == "hub":
                changed, crossed, w_chg = self._update_baseline_hub(name)
                if crossed:
                    domain_crossed = True
                if w_chg:
                    width_changed = True
                if changed:
                    for nxt in self._outgoing[vertex]:
                        if nxt not in in_queue:
                            heapq.heappush(heap, (self._topo_rank[nxt], nxt))
                            in_queue.add(nxt)
            else:
                tree = self._trees[name]
                seeds: list[_Node] = []
                for h_id in tree.emitters:
                    new_lbl = self._base_emitters[h_id].complement()
                    key: _Node = ("emit_rel", h_id)
                    if tree.fixed.get(key) is not new_lbl:
                        tree.fixed[key] = new_lbl
                        seeds.extend(tree.emit_targets.get(h_id, ()))
                for g_id in tree.gates:
                    new_val = self._compute_gate_value(
                        g_id, self._base_hub_states, self._base_emitters, None
                    )
                    if self._base_values.get(g_id) is not new_val:
                        self._base_values[g_id] = new_val
                        tree.fixed[("virtual", g_id)] = new_val.complement()
                        seeds.append(tree.gate_targets[g_id])
                tree_delta: dict[ArgId, Label] = {}
                for seed in seeds:
                    d, c = tree.propagate_in_place(seed)
                    clusters_visited += c
                    tree_delta.update(d)
                if tree_delta:
                    for a, lbl in tree_delta.items():
                        if a not in prev_cond and a in self._cond_labels:
                            prev_cond[a] = self._cond_labels[a]
                        self._base_labels[a] = lbl
                        base_delta[a] = lbl
                    for nxt in self._outgoing[vertex]:
                        if nxt not in in_queue:
                            heapq.heappush(heap, (self._topo_rank[nxt], nxt))
                            in_queue.add(nxt)

        # Tier 3: Selective K_min recomputation and affected-component re-sweeping
        k_min_recomputed = bool(macro_edges_added) or domain_crossed
        budget_reselect = self._max_worlds is not None and width_changed
        components_reswept = 0
        worlds_evaluated = 0
        cond_delta: dict[ArgId, Label] = {}

        if k_min_recomputed or budget_reselect:
            old_k_min = self._k_min
            new_k_min = self._compute_k_min() if k_min_recomputed else old_k_min
            cones_changed = any(
                (u in self._vertex_to_comp or u in self._omitted_vertices)
                for u, _ in macro_edges_added
            )
            if (
                new_k_min != old_k_min
                or budget_reselect
                or (bool(new_k_min) and cones_changed)
            ):
                # Recompute component partition & re-sweep affected or changed components
                old_cond_snapshot = dict(self._cond_labels)
                worlds_evaluated, extra_clusters, components_reswept = (
                    self._rebuild_all_conditioning()
                )
                clusters_visited += extra_clusters
                for a, lbl in self._cond_labels.items():
                    if old_cond_snapshot.get(a) is not lbl or a in new_args:
                        cond_delta[a] = lbl
                return IncrementalUpdate(
                    changed_labels=cond_delta,
                    clusters_visited=clusters_visited,
                    macro_vertices_visited=macro_visited,
                    k_min_recomputed=True,
                    components_reswept=components_reswept,
                    worlds_evaluated=worlds_evaluated,
                )

        # K_min & component partition unchanged: update outside-cone vertices in O(|delta|),
        # sweep sink trees locally under cached component worlds, and full-sweep only
        # components whose hubs or hub-feeding trees were touched!
        full_resweep_comps: set[int] = set()
        sink_trees_by_comp: dict[int, set[ArgId]] = {}
        for v in touched_vertices:
            idx = self._vertex_to_comp.get(v)
            if idx is not None:
                kind, name = v
                if kind == "tree" and not self._outgoing[v]:
                    sink_trees_by_comp.setdefault(idx, set()).add(name)
                else:
                    full_resweep_comps.add(idx)
            else:
                kind, name = v
                if kind == "tree":
                    for g_id in self._trees[name].gates:
                        self._cond_values[g_id] = self._base_values[g_id]
                elif name in self._base_emitters:
                    self._cond_emitters[name] = self._base_emitters[name]
            # Wake any downstream component whose boundary reads `v`
            for nxt in self._outgoing[v]:
                n_idx = self._vertex_to_comp.get(nxt)
                if n_idx is not None:
                    full_resweep_comps.add(n_idx)

        # Update outside-cone arguments from `base_delta` and `new_args` in O(|delta|).
        for a in base_delta:
            if self._vertex_to_comp.get(("tree", self._tree_of[a])) is None:
                self._cond_labels[a] = self._base_labels[a]
        for a in new_args:
            if self._vertex_to_comp.get(("tree", self._tree_of[a])) is None:
                self._cond_labels[a] = self._base_labels[a]

        for idx in full_resweep_comps:
            sink_trees_by_comp.pop(idx, None)

        if full_resweep_comps:
            resweep_delta, w_full, extra_clusters = self._resweep_components(
                full_resweep_comps
            )
            worlds_evaluated += w_full
            clusters_visited += extra_clusters
            components_reswept += len(full_resweep_comps)
            cond_delta.update(resweep_delta)

        for comp_idx, sink_roots in sorted(sink_trees_by_comp.items()):
            sink_delta, w_sink, extra_clusters = self._resweep_sink_trees(
                comp_idx, sink_roots, base_delta, new_args
            )
            worlds_evaluated += w_sink
            clusters_visited += extra_clusters
            components_reswept += 1
            cond_delta.update(sink_delta)

        for a in base_delta:
            cur = self._cond_labels[a]
            if prev_cond.get(a) is not cur or a in new_args:
                cond_delta[a] = cur
        for a in new_args:
            cond_delta[a] = self._cond_labels[a]

        return IncrementalUpdate(
            changed_labels=cond_delta,
            clusters_visited=clusters_visited,
            macro_vertices_visited=macro_visited,
            k_min_recomputed=k_min_recomputed,
            components_reswept=components_reswept,
            worlds_evaluated=worlds_evaluated,
        )

    def _compute_k_min(self) -> frozenset[HubId]:
        removed = {
            ("hub", h_id)
            for h_id, st in self._base_hub_states.items()
            if len(st.worlds) == 1
        }
        reduced = {
            v: tuple(t for t in self._outgoing[v] if t not in removed)
            for v in self._topo_order
            if v not in removed
        }
        return _min_conditioning_set(reduced)

    def _cone_of_hub(self, hub_id: HubId) -> set[Vertex]:
        start: Vertex = ("hub", hub_id)
        seen = {start}
        stack = [start]
        while stack:
            for t in self._outgoing[stack.pop()]:
                if t not in seen:
                    seen.add(t)
                    stack.append(t)
        return seen

    def _rebuild_all_conditioning(self) -> tuple[int, int, int]:
        """Recompute K_min, nested budget prefix, and component sweeps."""
        self._k_min = self._compute_k_min()
        depth: dict[Vertex, int] = dict.fromkeys(self._topo_order, 0)
        for vertex in self._topo_order:
            next_d = depth[vertex] + 1
            for target in self._outgoing[vertex]:
                if next_d > depth[target]:
                    depth[target] = next_d
        ordered_k_min = sorted(self._k_min, key=lambda h_id: (depth[("hub", h_id)], h_id))
        requested_cones = {name: self._cone_of_hub(name) for name in ordered_k_min}
        selected_cones = (
            requested_cones
            if self._max_worlds is None
            else _choose_subset(requested_cones, self._base_hub_states, self._max_worlds)
        )
        omitted: set[Vertex] = set()
        for h_id, cone in requested_cones.items():
            if h_id not in selected_cones:
                omitted.update(cone)
        self._omitted_vertices = frozenset(omitted)

        self._cond_labels = dict(self._base_labels)
        self._cond_emitters = dict(self._base_emitters)
        self._cond_values = dict(self._base_values)
        self._comp_hubs = []
        self._comp_cones = []
        self._comp_results = []
        self._comp_worlds = []
        self._tree_cond_overrides = {}
        self._vertex_to_comp = {}
        used: set[HubId] = set()
        total_worlds = 0
        total_clusters = 0

        for subgroup, subcones in _components(selected_cones):
            comp_idx = len(self._comp_hubs)
            chosen = frozenset(subgroup)
            used.update(chosen)
            comp_cone: frozenset[Vertex] = frozenset().union(*subcones.values())
            self._comp_hubs.append(subgroup)
            self._comp_cones.append(comp_cone)
            for v in comp_cone:
                self._vertex_to_comp[v] = comp_idx
            c_lbl, c_emit, c_val, worlds, cl_vis, w_ctx, tree_ovs = self._sweep_component(
                chosen, comp_cone
            )
            self._comp_results.append((c_lbl, c_emit, c_val, worlds))
            self._comp_worlds.append(w_ctx)
            self._tree_cond_overrides.update(tree_ovs)
            self._cond_labels.update(c_lbl)
            self._cond_emitters.update(c_emit)
            self._cond_values.update(c_val)
            total_worlds += worlds
            total_clusters += cl_vis

        self._used_hubs = frozenset(used)
        self._world_count = total_worlds
        return total_worlds, total_clusters, len(self._comp_hubs)

    def _resweep_components(
        self, indices: set[int]
    ) -> tuple[dict[ArgId, Label], int, int]:
        delta: dict[ArgId, Label] = {}
        total_worlds = 0
        total_clusters = 0
        for comp_idx in sorted(indices):
            chosen = frozenset(self._comp_hubs[comp_idx])
            cone = self._comp_cones[comp_idx]
            old_lbl, _, _, old_worlds = self._comp_results[comp_idx]
            c_lbl, c_emit, c_val, worlds, cl_vis, w_ctx, tree_ovs = self._sweep_component(
                chosen, cone
            )
            self._comp_results[comp_idx] = (c_lbl, c_emit, c_val, worlds)
            self._comp_worlds[comp_idx] = w_ctx
            self._tree_cond_overrides.update(tree_ovs)
            self._world_count += worlds - old_worlds
            total_worlds += worlds
            total_clusters += cl_vis
            for a, lbl in c_lbl.items():
                if old_lbl.get(a) is not lbl or self._cond_labels.get(a) is not lbl:
                    delta[a] = lbl
                self._cond_labels[a] = lbl
            self._cond_emitters.update(c_emit)
            self._cond_values.update(c_val)
        return delta, total_worlds, total_clusters

    def _resweep_sink_trees(
        self,
        comp_idx: int,
        sink_roots: set[ArgId],
        base_delta: Mapping[ArgId, Label],
        new_args: tuple[ArgId, ...],
    ) -> tuple[dict[ArgId, Label], int, int]:
        """Re-sweep ONLY modified sink trees (outdeg_Mac == 0) under cached component worlds.

        Touches only O(|W(C)| * visited SCCs) nodes — completely independent of both
        the rest of the component cone and the untouched subtrees of each sink tree.
        """
        world_contexts = self._comp_worlds[comp_idx]
        comp_lbl_cache = self._comp_results[comp_idx][0]
        delta: dict[ArgId, Label] = {}
        clusters_visited = 0

        class _Overlay(Mapping[str, Label]):
            __slots__ = ("base", "ov")

            def __init__(self, base: Mapping[str, Label], ov: Mapping[str, Label]) -> None:
                self.base = base
                self.ov = ov

            def __getitem__(self, key: str) -> Label:
                return self.ov[key] if key in self.ov else self.base[key]

            def __iter__(self) -> Iterator[str]:
                return iter(self.base)

            def __len__(self) -> int:
                return len(self.base)

        class _HubOverlay(Mapping[HubId, HubState]):
            __slots__ = ("base", "ov")

            def __init__(
                self, base: Mapping[HubId, HubState], ov: Mapping[HubId, HubState]
            ) -> None:
                self.base = base
                self.ov = ov

            def __getitem__(self, key: HubId) -> HubState:
                return self.ov[key] if key in self.ov else self.base[key]

            def __iter__(self) -> Iterator[HubId]:
                return iter(self.base)

            def __len__(self) -> int:
                return len(self.base)

        for root_id in sorted(sink_roots):
            tree = self._trees[root_id]
            old_ov = self._tree_cond_overrides.get(root_id, set())
            ever_overridden: set[ArgId] = set()
            world_ovs: list[dict[ArgId, Label]] = []
            cons_gvals: dict[ArgId, Label] = {}

            for w_idx, (choices, ov_emitters, ov_hubs) in enumerate(world_contexts):
                emit_view = _Overlay(self._base_emitters, ov_emitters)
                hub_view = _HubOverlay(self._base_hub_states, ov_hubs)
                new_fixed: dict[_Node, Label] = {
                    ("emit_rel", h_id): emit_view[h_id].complement() for h_id in tree.emitters
                }
                for g_id in tree.gates:
                    val = self._compute_gate_value(g_id, hub_view, emit_view, choices)
                    new_fixed[("virtual", g_id)] = val.complement()
                    if w_idx == 0:
                        cons_gvals[g_id] = val
                    elif cons_gvals[g_id] is not val:
                        cons_gvals[g_id] = Label.UNDEC
                arg_ov, vis = tree.evaluate_with_fixed_overlay(new_fixed)
                clusters_visited += vis
                ever_overridden.update(arg_ov.keys())
                world_ovs.append(arg_ov)

            for g_id, val in cons_gvals.items():
                self._cond_values[g_id] = val

            # Update only touched arguments: old overrides, new overrides, base_delta, new_args.
            touched_args: set[ArgId] = set(old_ov) | ever_overridden
            for a in base_delta:
                if self._tree_of.get(a) == root_id:
                    touched_args.add(a)
            for a in new_args:
                if self._tree_of.get(a) == root_id:
                    touched_args.add(a)

            for a in touched_args:
                base_lbl = self._base_labels[a]
                if a not in ever_overridden:
                    new_lbl = base_lbl
                else:
                    first_lbl = world_ovs[0].get(a, base_lbl)
                    new_lbl = first_lbl
                    for ov in world_ovs[1:]:
                        if ov.get(a, base_lbl) is not first_lbl:
                            new_lbl = Label.UNDEC
                            break
                if self._cond_labels.get(a) is not new_lbl or a in new_args:
                    delta[a] = new_lbl
                self._cond_labels[a] = new_lbl
                comp_lbl_cache[a] = new_lbl

            self._tree_cond_overrides[root_id] = ever_overridden

        return delta, len(world_contexts), clusters_visited

    def _sweep_component(
        self, chosen: frozenset[HubId], cone: frozenset[Vertex]
    ) -> tuple[
        dict[ArgId, Label],
        dict[HubId, Label],
        dict[ArgId, Label],
        int,
        int,
        list[tuple[dict[HubId, Choice], dict[HubId, Label], dict[HubId, HubState]]],
        dict[ArgId, set[ArgId]],
    ]:
        """DFS topological segment sweep using Tier-1 SCC-path overlays per tree."""
        order = tuple(sorted(cone, key=self._topo_rank.__getitem__))
        cone_args = [
            a for kind, name in order if kind == "tree" for a in self._trees[name].arguments
        ]
        cone_emitters = [
            name
            for kind, name in order
            if kind == "hub" and self._hubs[name].beta is not None
        ]
        cone_gates = [
            g for kind, name in order if kind == "tree" for g in self._trees[name].gates
        ]

        stops = [i for i, (k, n) in enumerate(order) if k == "hub" and n in chosen]
        stops.append(len(order))

        # Overlay maps relative to baseline (only modified cone entries are written)
        ov_labels: dict[ArgId, Label] = {}
        ov_emitters: dict[HubId, Label] = {}
        ov_values: dict[ArgId, Label] = {}
        ov_hubs: dict[HubId, HubState] = {}
        choices: dict[HubId, Choice] = {}
        last_tree_ov: dict[ArgId, set[ArgId]] = {}
        tree_ever_ov: dict[ArgId, set[ArgId]] = {
            name: set() for kind, name in order if kind == "tree"
        }

        cons_labels: dict[ArgId, Label] = {}
        cons_emitters: dict[HubId, Label] = {}
        cons_values: dict[ArgId, Label] = {}
        world_contexts: list[
            tuple[dict[HubId, Choice], dict[HubId, Label], dict[HubId, HubState]]
        ] = []
        worlds = 0
        clusters_visited = 0

        class _Overlay(Mapping[str, Label]):
            __slots__ = ("base", "ov")

            def __init__(self, base: Mapping[str, Label], ov: Mapping[str, Label]) -> None:
                self.base = base
                self.ov = ov

            def __getitem__(self, key: str) -> Label:
                return self.ov[key] if key in self.ov else self.base[key]

            def __iter__(self) -> Iterator[str]:
                return iter(self.base)

            def __len__(self) -> int:
                return len(self.base)

        class _HubOverlay(Mapping[HubId, HubState]):
            __slots__ = ("base", "ov")

            def __init__(
                self, base: Mapping[HubId, HubState], ov: Mapping[HubId, HubState]
            ) -> None:
                self.base = base
                self.ov = ov

            def __getitem__(self, key: HubId) -> HubState:
                return self.ov[key] if key in self.ov else self.base[key]

            def __iter__(self) -> Iterator[HubId]:
                return iter(self.base)

            def __len__(self) -> int:
                return len(self.base)

        lbl_view = _Overlay(self._base_labels, ov_labels)
        emit_view = _Overlay(self._base_emitters, ov_emitters)
        hub_view = _HubOverlay(self._base_hub_states, ov_hubs)

        def step_vertex(v: Vertex) -> int:
            kind, name = v
            if kind == "hub":
                hub = self._hubs[name]
                st = hub_state(hub, lbl_view)
                ov_hubs[name] = st
                if hub.beta is not None:
                    if name in choices:
                        ch = choices[name]
                        ov_emitters[name] = (
                            Label.IN if ch is not None and hub.beta[ch] else Label.OUT
                        )
                    else:
                        vals = {
                            arg: option_value(hub.beta[arg], emit_view)
                            for arg in st.survivors
                        }
                        ov_emitters[name] = hub_value(HubTemplate.ALL, st, vals)
                return 0
            tree = self._trees[name]
            new_fixed: dict[_Node, Label] = {
                ("emit_rel", h_id): emit_view[h_id].complement() for h_id in tree.emitters
            }
            for g_id in tree.gates:
                val = self._compute_gate_value(g_id, hub_view, emit_view, choices)
                ov_values[g_id] = val
                new_fixed[("virtual", g_id)] = val.complement()
            # Clear only previous overrides for this tree (O(|last_ov|), not O(|T|))
            prev_ov = last_tree_ov.get(name)
            if prev_ov:
                for a in prev_ov:
                    ov_labels.pop(a, None)
            arg_ov, vis = tree.evaluate_with_fixed_overlay(new_fixed)
            if arg_ov:
                ov_labels.update(arg_ov)
                ov_keys = set(arg_ov.keys())
                last_tree_ov[name] = ov_keys
                tree_ever_ov[name].update(ov_keys)
            else:
                last_tree_ov[name] = set()
            return vis

        stack: list[Iterator[Choice]] = []
        depth = start = 0
        while depth >= 0:
            stop = stops[depth]
            if len(stack) == depth:
                for idx in range(start, stop):
                    clusters_visited += step_vertex(order[idx])
                if depth == len(stops) - 1:
                    first = worlds == 0
                    _merge_dict(cons_labels, self._base_labels, cone_args, ov_labels, first)
                    _merge_dict(
                        cons_emitters, self._base_emitters, cone_emitters, ov_emitters, first
                    )
                    _merge_dict(cons_values, self._base_values, cone_gates, ov_values, first)
                    world_contexts.append(
                        (dict(choices), dict(ov_emitters), dict(ov_hubs))
                    )
                    worlds += 1
                    depth -= 1
                    continue
                hub = self._hubs[order[stop][1]]
                run_worlds = hub_state(hub, lbl_view).worlds
                stack.append(
                    iter(sorted(run_worlds, key=lambda c: (c is None, c or "")))
                )
            hub_id = order[stop][1]
            for ch in stack[depth]:
                choices[hub_id] = ch
                depth += 1
                start = stop
                break
            else:
                del choices[hub_id]
                stack.pop()
                depth -= 1

        return (
            cons_labels,
            cons_emitters,
            cons_values,
            worlds,
            clusters_visited,
            world_contexts,
            tree_ever_ov,
        )

    # ------------------------------------------------------------------
    # Result projection (matches evaluate_conditioned bit-for-bit)
    # ------------------------------------------------------------------

    def result(self) -> EvaluationResult:
        """Build an `EvaluationResult` matching `evaluate_conditioned(framework)`."""
        states = {
            h_id: hub_state(hub, self._cond_labels) for h_id, hub in self._hubs.items()
        }
        display = dict(self._cond_labels)
        for h_id, hub in self._hubs.items():
            current = states[h_id]
            committed = (
                len(current.clean) == 1
                and current.clean == current.survivors
                and current.exhaustive
            )
            for arg in hub.options:
                if arg in current.survivors:
                    display[arg] = Label.IN if committed else Label.UNDEC
        budget_undec = frozenset(
            arg
            for kind, name in self._omitted_vertices
            if kind == "tree"
            for arg in self._trees[name].arguments
            if self._cond_labels[arg] is Label.UNDEC
        )
        return EvaluationResult(
            labels=self._cond_labels,
            display_labels=display,
            emitter_labels=self._cond_emitters,
            template_values=self._cond_values,
            hub_states=states,
            conditioning_set=self._used_hubs,
            world_count=self._world_count,
            budget_exhausted=bool(self._omitted_vertices),
            budget_undec=budget_undec,
        )
