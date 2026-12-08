"""Bottom-up, read-once, and cutset-conditioned DeCAF v0.7.0 evaluation."""

from __future__ import annotations

from collections import ChainMap
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass, field
from itertools import product
from math import prod

from .errors import DecafError
from .flatten import _grounded
from .templates import (
    active_winners_2val,
    composite_value,
    fixed_choice_value,
    fixed_record_gate_value,
    hub_state,
    hub_value,
    is_resolution_hub_template,
    option_value,
    record_gate_value,
    record_state,
)
from .types import (
    Choice,
    DeCAF,
    EntryKind,
    EvaluationResult,
    HubState,
    Label,
    Record,
    RecordState,
    RecordWorld,
    WorldTrace,
)
from .validation import MacroGraph, Vertex, validate

__all__ = [
    "compute_fork_set",
    "compute_min_conditioning_set",
    "conditioning_conditions",
    "evaluate",
    "evaluate_conditioned",
    "is_conditioning_set",
    "is_read_once",
    "reduced_macro_graph",
]

_Node = tuple[str, str]
_COND_KINDS = frozenset(("hub", "record", "gate"))


@dataclass(slots=True)
class _Tree:
    arguments: tuple[str, ...]
    attacks: list[tuple[_Node, _Node]] = field(default_factory=list)
    record_gates: list[str] = field(default_factory=list)
    composites: list[str] = field(default_factory=list)
    hub_gates: list[str] = field(default_factory=list)
    external_reliances: set[str] = field(default_factory=set)
    helpers: list[_Node] = field(default_factory=list)


@dataclass(slots=True)
class _State:
    labels: ChainMap[str, Label] = field(default_factory=ChainMap)
    values: ChainMap[str, Label] = field(default_factory=ChainMap)
    hubs: ChainMap[str, HubState] = field(default_factory=ChainMap)
    records: ChainMap[str, RecordState] = field(default_factory=ChainMap)
    choices: dict[str, Choice] = field(default_factory=dict)
    record_worlds: dict[str, RecordWorld] = field(default_factory=dict)
    gate_choices: dict[str, Label] = field(default_factory=dict)

    def branch(self) -> _State:
        return _State(
            self.labels.new_child(),
            self.values.new_child(),
            self.hubs.new_child(),
            self.records.new_child(),
        )


def _record_worlds(
    record: Record,
    labels: Mapping[str, Label],
    *,
    has_active: bool,
    has_history: bool,
) -> tuple[RecordWorld, ...]:
    """Enumerate all legal worlds for conditioning on a Record vertex."""
    state = record_state(record, labels)
    if not has_history:
        if not has_active:
            return (RecordWorld(None),)
        return tuple(
            RecordWorld(choice)
            for choice in sorted(state.active_worlds, key=lambda c: (c is None, c or ""))
        )

    # Record has History gates (and possibly Active gates too):
    # branch over UNDEC entries (and bars if Active gates also read this record).
    entry_ids = [e.arg_id for e in record.entries]
    undec_entries = [eid for eid in entry_ids if labels[eid] is Label.UNDEC]
    bar_ids = [b.arg_id for b in record.supersedes] if has_active else []
    undec_bars = [bid for bid in bar_ids if labels[bid] is Label.UNDEC]

    worlds_seen: set[tuple[Choice, tuple[tuple[str, bool], ...]]] = set()
    result: list[RecordWorld] = []
    for e_bits in product((False, True), repeat=len(undec_entries)):
        entry_truths = {eid: labels[eid] is Label.IN for eid in entry_ids}
        for eid, bit in zip(undec_entries, e_bits, strict=True):
            entry_truths[eid] = bit
        truth_key = tuple((eid, entry_truths[eid]) for eid in entry_ids)

        if not has_active:
            key: tuple[Choice, tuple[tuple[str, bool], ...]] = (None, truth_key)
            if key not in worlds_seen:
                worlds_seen.add(key)
                result.append(RecordWorld(None, entry_truths))
            continue

        for b_bits in product((False, True), repeat=len(undec_bars)):
            bar_truths = {bid: labels[bid] is Label.IN for bid in bar_ids}
            for bid, bit in zip(undec_bars, b_bits, strict=True):
                bar_truths[bid] = bit
            winners = active_winners_2val(record, entry_truths, bar_truths)
            choices: tuple[Choice, ...] = (
                tuple(sorted(winners)) if winners else (None,)
            )
            for ch in choices:
                key = (ch, truth_key)
                if key not in worlds_seen:
                    worlds_seen.add(key)
                    result.append(RecordWorld(ch, entry_truths))
    return tuple(result)


def _domain_size(
    graph: MacroGraph,
    vertex: Vertex,
    labels: Mapping[str, Label],
    hub_states: Mapping[str, HubState],
    record_states: Mapping[str, RecordState],
) -> int:
    kind, name = vertex
    if kind == "hub":
        return len(hub_states[name].worlds)
    if kind == "gate":
        return 2 if labels[name] is Label.UNDEC else 1
    if kind == "record":
        has_act = name in graph.record_has_active_gates
        has_hist = name in graph.record_has_history_gates
        if not has_hist:
            return len(record_states[name].active_worlds) if has_act else 1
        return len(
            _record_worlds(
                graph.records[name],
                labels,
                has_active=has_act,
                has_history=has_hist,
            )
        )
    return 1


def _cond_vertex_of(graph: MacroGraph, name: str) -> Vertex:
    if name in graph.choice_hubs:
        return ("hub", name)
    if name in graph.records:
        return ("record", name)
    if name in graph.record_gates or name in graph.composites:
        return ("gate", name)
    raise DecafError(f"unknown conditioning variable: {name!r}")


class _Engine:
    def __init__(self, framework: DeCAF) -> None:
        self.graph = validate(framework)
        self.trees = {root: _Tree(args) for root, args in self.graph.trees.items()}
        for edge in framework.attacks:
            tree = self.trees[self.graph.tree_of[edge.source]]
            tree.attacks.append((("arg", edge.source), ("arg", edge.target)))
        for rg in framework.record_gates:
            tree = self.trees[self.graph.tree_of[rg.id]]
            tree.record_gates.append(rg.id)
            tree.attacks.append((("virtual", rg.id), ("arg", rg.id)))
        for cg in framework.composites:
            tree = self.trees[self.graph.tree_of[cg.id]]
            tree.composites.append(cg.id)
            tree.attacks.append((("virtual", cg.id), ("arg", cg.id)))
        for hg in framework.hub_gates:
            tree = self.trees[self.graph.tree_of[hg.id]]
            tree.hub_gates.append(hg.id)
            tree.attacks.append((("virtual", hg.id), ("arg", hg.id)))
        for link in framework.reliances:
            tree = self.trees[self.graph.tree_of[link.target]]
            if link.source in self.graph.hub_gates:
                helper = ("hub_gate_rel", link.source)
                tree.helpers.append(helper)
                tree.attacks.append((("arg", link.source), helper))
                tree.attacks.append((helper, ("arg", link.target)))
            else:
                # 1-to-many reliance from a RecordGate or CompositeGate ("gate", source).
                helper = ("ext_rel", link.source)
                tree.external_reliances.add(link.source)
                tree.attacks.append((helper, ("arg", link.target)))

    def _gate_output(self, gate_id: str, state: _State) -> Label:
        if gate_id in state.gate_choices:
            return state.gate_choices[gate_id]
        return state.labels[gate_id]

    def step(self, vertex: Vertex, state: _State) -> None:
        kind, name = vertex
        if kind == "hub":
            hub = self.graph.choice_hubs[name]
            state.hubs[name] = hub_state(hub, state.labels)
            return
        if kind == "record":
            rec = self.graph.records[name]
            state.records[name] = record_state(rec, state.labels)
            return
        if kind == "gate":
            return

        tree = self.trees[name]
        fixed: dict[_Node, Label] = {
            ("ext_rel", source): self._gate_output(source, state).complement()
            for source in tree.external_reliances
        }
        for rg_id in tree.record_gates:
            rg = self.graph.record_gates[rg_id]
            rec = self.graph.records[rg.record_id]
            if rg.record_id in state.record_worlds:
                val = fixed_record_gate_value(rg, rec, state.record_worlds[rg.record_id])
            else:
                val = record_gate_value(rg, rec, state.records[rg.record_id])
            state.values[rg_id] = val
            fixed[("virtual", rg_id)] = val.complement()
        for cg_id in tree.composites:
            cg = self.graph.composites[cg_id]
            inputs = {inp: self._gate_output(inp, state) for inp in cg.inputs}
            val = composite_value(cg, inputs)
            state.values[cg_id] = val
            fixed[("virtual", cg_id)] = val.complement()
        for hg_id in tree.hub_gates:
            hg = self.graph.hub_gates[hg_id]
            if hg.source_hub in state.choices and is_resolution_hub_template(hg.template):
                choice = state.choices[hg.source_hub]
                opt_val = (
                    Label.UNDEC if choice is None else option_value(hg.beta.get(choice))
                )
                val = fixed_choice_value(hg.template, choice, opt_val)
            else:
                current = state.hubs[hg.source_hub]
                opt_vals = {
                    arg: option_value(hg.beta.get(arg)) for arg in current.survivors
                }
                val = hub_value(hg.template, current, opt_vals)
            state.values[hg_id] = val
            fixed[("virtual", hg_id)] = val.complement()

        arguments = [("arg", arg) for arg in tree.arguments]
        local = _grounded((*arguments, *tree.helpers, *fixed), tree.attacks, fixed)
        state.labels.update((arg, local[("arg", arg)]) for arg in tree.arguments)

    def baseline(self) -> _State:
        state = _State()
        for vertex in self.graph.topological_order:
            self.step(vertex, state)
        return state

    def sweep(
        self,
        order: tuple[Vertex, ...],
        selected: frozenset[Vertex],
        baseline: _State,
    ) -> Iterator[_State]:
        """Yield admissible completed runs; each prefix is evaluated once."""
        state = baseline.branch()
        stops = [i for i, vertex in enumerate(order) if vertex in selected]
        stops.append(len(order))
        stack: list[Iterator[object]] = []
        depth = start = 0
        while depth >= 0:
            stop = stops[depth]
            if len(stack) == depth:
                for index in range(start, stop):
                    self.step(order[index], state)
                if depth == len(stops) - 1:
                    yield state
                    depth -= 1
                    continue
                kind, name = order[stop]
                if kind == "hub":
                    worlds = hub_state(self.graph.choice_hubs[name], state.labels).worlds
                    stack.append(
                        iter(sorted(worlds, key=lambda c: (c is None, c or "")))
                    )
                elif kind == "record":
                    rworlds = _record_worlds(
                        self.graph.records[name],
                        state.labels,
                        has_active=name in self.graph.record_has_active_gates,
                        has_history=name in self.graph.record_has_history_gates,
                    )
                    stack.append(iter(rworlds))
                else:
                    assert kind == "gate"
                    cur = state.labels[name]
                    gworlds = (Label.OUT, Label.IN) if cur is Label.UNDEC else (cur,)
                    stack.append(iter(gworlds))
            kind, name = order[stop]
            for val in stack[depth]:
                if kind == "hub":
                    assert val is None or isinstance(val, str)
                    state.choices[name] = val
                elif kind == "record":
                    assert isinstance(val, RecordWorld)
                    state.record_worlds[name] = val
                else:
                    assert isinstance(val, Label)
                    state.gate_choices[name] = val
                depth += 1
                start = stop
                break
            else:
                if kind == "hub":
                    state.choices.pop(name, None)
                elif kind == "record":
                    state.record_worlds.pop(name, None)
                else:
                    state.gate_choices.pop(name, None)
                stack.pop()
                depth -= 1


def _reduce(
    graph: MacroGraph,
    labels: Mapping[str, Label],
    hub_states: Mapping[str, HubState],
    record_states: Mapping[str, RecordState],
) -> dict[Vertex, tuple[Vertex, ...]]:
    removed = {
        vertex
        for vertex in graph.topological_order
        if vertex[0] in _COND_KINDS
        and _domain_size(graph, vertex, labels, hub_states, record_states) == 1
    }
    return {
        vertex: tuple(target for target in graph.outgoing[vertex] if target not in removed)
        for vertex in graph.topological_order
        if vertex not in removed
    }


def reduced_macro_graph(
    framework: DeCAF, result: EvaluationResult
) -> dict[Vertex, tuple[Vertex, ...]]:
    """Return Definition 10's reduced multigraph from a baseline result, in topological order."""
    return _reduce(validate(framework), result.labels, result.hub_states, result.record_states)


def _paths(
    outgoing: Mapping[Vertex, tuple[Vertex, ...]],
    source: Vertex,
    stop: frozenset[Vertex],
) -> tuple[dict[Vertex, int], dict[Vertex, int]]:
    counts = {source: 1}
    min_lengths = {source: 1}
    for vertex, targets in outgoing.items():
        if vertex not in counts or vertex in stop:
            continue
        for target in targets:
            counts[target] = min(2, counts.get(target, 0) + counts[vertex])
            length = min_lengths[vertex] + 1
            min_lengths[target] = min(min_lengths.get(target, length), length)
    return counts, min_lengths


def _forks(outgoing: Mapping[Vertex, tuple[Vertex, ...]]) -> frozenset[str]:
    return frozenset(
        vertex[1]
        for vertex in outgoing
        if vertex[0] in _COND_KINDS
        and 2 in _paths(outgoing, vertex, frozenset())[0].values()
    )


def compute_fork_set(framework: DeCAF, result: EvaluationResult) -> frozenset[str]:
    return _forks(reduced_macro_graph(framework, result))


def _has_immediate_fork(outgoing: Mapping[Vertex, tuple[Vertex, ...]], source: Vertex) -> bool:
    arrivals: dict[Vertex, tuple[int, bool]] = {}

    def record(vertex: Vertex, index: int) -> None:
        first, _ = arrivals.setdefault(vertex, (index, False))
        if first != index:
            arrivals[vertex] = (first, True)

    for index, target in enumerate(outgoing[source]):
        record(target, index)
    for vertex, targets in outgoing.items():
        arrival = arrivals.get(vertex)
        if arrival is None:
            continue
        first, has_second = arrival
        if has_second:
            return True
        for target in targets:
            record(target, first)
    return False


def _min_conditioning_set(outgoing: dict[Vertex, tuple[Vertex, ...]]) -> frozenset[str]:
    selected = {
        vertex
        for vertex, targets in outgoing.items()
        if vertex[0] in _COND_KINDS
        and len(targets) >= 2
        and _has_immediate_fork(outgoing, vertex)
    }
    reaches_selected: dict[Vertex, bool] = {}
    for vertex in reversed(outgoing):
        targets = outgoing[vertex]
        reaches_selected[vertex] = any(
            target in selected or reaches_selected[target] for target in targets
        )
        if vertex[0] in _COND_KINDS and len(targets) >= 2 and reaches_selected[vertex]:
            selected.add(vertex)
    return frozenset(vertex[1] for vertex in selected)


def compute_min_conditioning_set(framework: DeCAF, result: EvaluationResult) -> frozenset[str]:
    """Find the unique least structural conditioning set K_min from a baseline result."""
    return _min_conditioning_set(reduced_macro_graph(framework, result))


def _check_vars(graph: MacroGraph, names: Iterable[str]) -> frozenset[Vertex]:
    return frozenset(_cond_vertex_of(graph, name) for name in names)


def conditioning_conditions(
    framework: DeCAF,
    result: EvaluationResult,
    variables: Iterable[str],
) -> tuple[bool, bool]:
    """Check Definition 10(a) and (b) independently, including parallel paths."""
    graph = validate(framework)
    outgoing = _reduce(graph, result.labels, result.hub_states, result.record_states)
    selected = _check_vars(graph, variables)
    a = b = True
    for vertex in outgoing:
        if vertex[0] not in _COND_KINDS or vertex in selected:
            continue
        counts, min_lengths = _paths(outgoing, vertex, selected)
        a = a and 2 not in counts.values()
        hits = selected & counts.keys()
        if hits:
            b = b and len(hits) == 1 and min_lengths[next(iter(hits))] == len(counts)
    return a, b


def is_conditioning_set(
    framework: DeCAF, result: EvaluationResult, variables: Iterable[str]
) -> bool:
    return all(conditioning_conditions(framework, result, variables))


def is_read_once(framework: DeCAF, result: EvaluationResult) -> bool:
    return not compute_fork_set(framework, result)


def _cone(graph: MacroGraph, start: Vertex) -> set[Vertex]:
    seen = {start}
    stack = [start]
    while stack:
        for target in graph.outgoing[stack.pop()]:
            if target not in seen:
                seen.add(target)
                stack.append(target)
    return seen


def _components(
    cones: Mapping[Vertex, set[Vertex]],
) -> Iterator[tuple[tuple[Vertex, ...], dict[Vertex, set[Vertex]]]]:
    seen: dict[Vertex, Vertex] = {}
    parent = {v: v for v in cones}

    def root(v: Vertex) -> Vertex:
        while v != parent[v]:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for v, cone in cones.items():
        for vertex in cone:
            owner = seen.setdefault(vertex, v)
            parent[root(owner)] = root(v)
    groups: dict[Vertex, list[Vertex]] = {}
    for v in cones:
        groups.setdefault(root(v), []).append(v)
    for group in groups.values():
        yield tuple(group), {v: cones[v] for v in group}


def _choose_subset(
    graph: MacroGraph,
    cones: Mapping[Vertex, set[Vertex]],
    baseline: _State,
    budget: int,
) -> dict[Vertex, set[Vertex]]:
    widths = {
        v: _domain_size(graph, v, baseline.labels, baseline.hubs, baseline.records)
        for v in cones
    }
    chosen: dict[Vertex, set[Vertex]] = {}
    for v, cone in cones.items():
        candidate = {**chosen, v: cone}
        passes = sum(
            prod(widths[name] for name in group) for group, _ in _components(candidate)
        )
        if passes > budget:
            break
        chosen = candidate
    return chosen


def _merge(output: dict[str, Label], run: Mapping[str, Label], first: bool) -> None:
    if first:
        output.update(run)
        return
    for key, label in run.items():
        if label is not output[key]:
            output[key] = Label.UNDEC


def _result(
    graph: MacroGraph,
    labels: dict[str, Label],
    values: dict[str, Label],
    selected: frozenset[str] = frozenset(),
    count: int = 0,
    omitted: frozenset[Vertex] = frozenset(),
    traces: tuple[WorldTrace, ...] = (),
) -> EvaluationResult:
    h_states = {name: hub_state(hub, labels) for name, hub in graph.choice_hubs.items()}
    r_states = {name: record_state(rec, labels) for name, rec in graph.records.items()}
    display = labels.copy()
    for name, hub in graph.choice_hubs.items():
        current = h_states[name]
        committed = (
            len(current.clean) == 1
            and current.clean == current.survivors
            and current.non_empty
        )
        for arg in hub.options:
            if arg in current.survivors:
                display[arg] = Label.IN if committed else Label.UNDEC
    for name, rec in graph.records.items():
        rstate = r_states[name]
        committed = (
            len(rstate.active_clean) == 1
            and rstate.active_clean == rstate.active_survivors
        )
        for entry in rec.entries:
            if entry.kind is EntryKind.MISSING:
                continue
            if entry.arg_id in rstate.active_survivors:
                display[entry.arg_id] = Label.IN if committed else Label.UNDEC
            elif labels[entry.arg_id] is not Label.OUT:
                # Suppressed in Active scope.
                display[entry.arg_id] = Label.OUT
    budget_undec = frozenset(
        arg
        for kind, name in omitted
        if kind == "tree"
        for arg in graph.trees[name]
        if labels[arg] is Label.UNDEC
    )
    return EvaluationResult(
        labels=labels,
        display_labels=display,
        template_values=values,
        hub_states=h_states,
        record_states=r_states,
        conditioning_set=selected,
        world_count=count,
        budget_exhausted=bool(omitted),
        budget_undec=budget_undec,
        world_traces=traces,
    )


def evaluate(framework: DeCAF) -> EvaluationResult:
    """Compute the unconditioned per-component labelling L."""
    engine = _Engine(framework)
    state = engine.baseline()
    return _result(engine.graph, dict(state.labels), dict(state.values))


def evaluate_conditioned(
    framework: DeCAF,
    conditioning_set: Iterable[str] | None = None,
    *,
    max_worlds: int | None = None,
    trace: bool = False,
) -> EvaluationResult:
    """Condition on the given variables (unique minimum K_min when omitted)."""
    if max_worlds is not None and (type(max_worlds) is not int or max_worlds < 0):
        raise DecafError("max_worlds must be a non-negative integer or None")
    engine = _Engine(framework)
    graph = engine.graph
    baseline = engine.baseline()
    if conditioning_set is None:
        req_names = _min_conditioning_set(
            _reduce(graph, baseline.labels, baseline.hubs, baseline.records)
        )
        requested = frozenset(_cond_vertex_of(graph, n) for n in req_names)
    else:
        requested = _check_vars(graph, conditioning_set)

    labels = dict(baseline.labels)
    values = dict(baseline.values)
    traces: list[WorldTrace] = []
    omitted: set[Vertex] = set()
    used: set[str] = set()
    count = 0

    position = {vertex: i for i, vertex in enumerate(graph.topological_order)}
    depth: dict[Vertex, int] = dict.fromkeys(graph.topological_order, 0)
    for vertex in graph.topological_order:
        next_d = depth[vertex] + 1
        for target in graph.outgoing[vertex]:
            if next_d > depth[target]:
                depth[target] = next_d

    ordered_requested = sorted(requested, key=lambda v: (depth[v], v[0], v[1]))
    requested_cones = {v: _cone(graph, v) for v in ordered_requested}
    selected_cones = (
        requested_cones
        if max_worlds is None
        else _choose_subset(graph, requested_cones, baseline, max_worlds)
    )
    for v, cone in requested_cones.items():
        if v not in selected_cones:
            omitted.update(cone)

    for subgroup, subcones in _components(selected_cones):
        chosen = frozenset(subgroup)
        used.update(v[1] for v in chosen)
        cone = set().union(*subcones.values())
        order = tuple(sorted(cone, key=position.__getitem__))
        label_cons: dict[str, Label] = {}
        value_cons: dict[str, Label] = {}
        for i, run in enumerate(engine.sweep(order, chosen, baseline)):
            label_run = run.labels.maps[0]
            value_run = run.values.maps[0]
            _merge(label_cons, label_run, i == 0)
            _merge(value_cons, value_run, i == 0)
            if trace:
                traces.append(
                    WorldTrace(
                        run.choices,
                        run.record_worlds,
                        label_run,
                        value_run,
                        run.hubs.maps[0],
                        run.records.maps[0],
                    )
                )
            count += 1
        labels.update(label_cons)
        values.update(value_cons)

    return _result(
        graph,
        labels,
        values,
        frozenset(used),
        count,
        frozenset(omitted),
        tuple(traces),
    )
