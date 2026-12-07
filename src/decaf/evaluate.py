"""Bottom-up, read-once, and cutset-conditioned DeCAF evaluation."""

from __future__ import annotations

from collections import ChainMap
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass, field
from math import prod

from .errors import DecafError
from .flatten import _grounded
from .templates import (
    dependency_value,
    fixed_choice_value,
    hub_state,
    hub_value,
    is_resolution_template,
    option_value,
)
from .types import Choice, DeCAF, EvaluationResult, HubState, HubTemplate, Label, WorldTrace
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


@dataclass(slots=True)
class _Tree:
    arguments: tuple[str, ...]
    attacks: list[tuple[_Node, _Node]] = field(default_factory=list)
    gates: list[str] = field(default_factory=list)
    emitters: set[str] = field(default_factory=set)
    helpers: list[_Node] = field(default_factory=list)


@dataclass(slots=True)
class _State:
    labels: ChainMap[str, Label] = field(default_factory=ChainMap)
    emitters: ChainMap[str, Label] = field(default_factory=ChainMap)
    values: ChainMap[str, Label] = field(default_factory=ChainMap)
    hubs: ChainMap[str, HubState] = field(default_factory=ChainMap)
    choices: dict[str, Choice] = field(default_factory=dict)

    def branch(self) -> _State:
        return _State(
            self.labels.new_child(),
            self.emitters.new_child(),
            self.values.new_child(),
            self.hubs.new_child(),
        )


class _Engine:
    def __init__(self, framework: DeCAF) -> None:
        self.graph = validate(framework)
        self.trees = {root: _Tree(args) for root, args in self.graph.trees.items()}
        for edge in framework.attacks:
            tree = self.trees[self.graph.tree_of[edge.source]]
            tree.attacks.append((("arg", edge.source), ("arg", edge.target)))
        for gate in framework.gates:
            tree = self.trees[self.graph.tree_of[gate.id]]
            tree.gates.append(gate.id)
            tree.attacks.append((("virtual", gate.id), ("arg", gate.id)))
        for link in framework.reliances:
            tree = self.trees[self.graph.tree_of[link.target]]
            if link.source in self.graph.gates:
                helper = ("gate reliance", link.source)
                tree.helpers.append(helper)
                tree.attacks.append((("arg", link.source), helper))
            else:
                helper = ("emitter reliance", link.source)
                tree.emitters.add(link.source)
            tree.attacks.append((helper, ("arg", link.target)))

    def step(self, vertex: Vertex, state: _State) -> None:
        kind, name = vertex
        if kind == "hub":
            hub = self.graph.hubs[name]
            current = state.hubs[name] = hub_state(hub, state.labels)
            if hub.beta is not None:
                if name in state.choices:
                    choice = state.choices[name]
                    state.emitters[name] = (
                        Label.IN if choice is not None and hub.beta[choice] else Label.OUT
                    )
                else:
                    values = {
                        arg: option_value(hub.beta[arg], state.emitters)
                        for arg in current.survivors
                    }
                    state.emitters[name] = hub_value(HubTemplate.ALL, current, values)
            return

        tree = self.trees[name]
        fixed = {
            ("emitter reliance", source): state.emitters[source].complement()
            for source in tree.emitters
        }
        for gate_id in tree.gates:
            value = state.values[gate_id] = self.template_value(gate_id, state)
            fixed[("virtual", gate_id)] = value.complement()
        arguments = [("arg", arg) for arg in tree.arguments]
        local = _grounded((*arguments, *tree.helpers, *fixed), tree.attacks, fixed)
        state.labels.update((arg, local[("arg", arg)]) for arg in tree.arguments)

    def template_value(self, gate_id: str, state: _State) -> Label:
        gate = self.graph.gates[gate_id]
        template = gate.template
        if not isinstance(template, HubTemplate):
            inputs = {hub_id: state.emitters[hub_id] for hub_id in gate.dependencies}
            return dependency_value(gate, inputs)
        source = gate.source_hub
        assert source is not None
        if source in state.choices and is_resolution_template(template):
            choice = state.choices[source]
            value = (
                Label.UNDEC
                if choice is None
                else option_value(gate.beta.get(choice), state.emitters)
            )
            return fixed_choice_value(template, choice, value)
        current = state.hubs[source]
        values = {
            arg: option_value(gate.beta.get(arg), state.emitters) for arg in current.survivors
        }
        return hub_value(template, current, values)

    def baseline(self) -> _State:
        state = _State()
        for vertex in self.graph.topological_order:
            self.step(vertex, state)
        return state

    def sweep(
        self,
        order: tuple[Vertex, ...],
        selected: frozenset[str],
        baseline: _State,
    ) -> Iterator[_State]:
        """Yield admissible completed runs; each prefix is evaluated once."""
        state = baseline.branch()
        stops = [
            i for i, (kind, name) in enumerate(order) if kind == "hub" and name in selected
        ]
        stops.append(len(order))
        # A shared scratch state is safe: before entering a new branch every
        # overwritten value is recomputed in topological order before it is read.
        stack: list[Iterator[Choice]] = []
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
                hub = self.graph.hubs[order[stop][1]]
                worlds = hub_state(hub, state.labels).worlds
                stack.append(
                    iter(sorted(worlds, key=lambda choice: (choice is None, choice or "")))
                )
            hub_id = order[stop][1]
            for choice in stack[depth]:
                state.choices[hub_id] = choice
                depth += 1
                start = stop
                break
            else:
                del state.choices[hub_id]
                stack.pop()
                depth -= 1


def _reduce(
    graph: MacroGraph, states: Mapping[str, HubState]
) -> dict[Vertex, tuple[Vertex, ...]]:
    removed = {("hub", name) for name in graph.hubs if len(states[name].worlds) == 1}
    return {
        vertex: tuple(target for target in graph.outgoing[vertex] if target not in removed)
        for vertex in graph.topological_order
        if vertex not in removed
    }


def reduced_macro_graph(
    framework: DeCAF, result: EvaluationResult
) -> dict[Vertex, tuple[Vertex, ...]]:
    """Return Definition 10's reduced multigraph from a per-hub result, in topological order."""
    return _reduce(validate(framework), result.hub_states)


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
        if vertex[0] == "hub" and 2 in _paths(outgoing, vertex, frozenset())[0].values()
    )


def compute_fork_set(framework: DeCAF, result: EvaluationResult) -> frozenset[str]:
    return _forks(reduced_macro_graph(framework, result))


def _has_immediate_fork(outgoing: Mapping[Vertex, tuple[Vertex, ...]], hub: Vertex) -> bool:
    arrivals: dict[Vertex, tuple[int, bool]] = {}

    def record(vertex: Vertex, index: int) -> None:
        first, _ = arrivals.setdefault(vertex, (index, False))
        if first != index:
            arrivals[vertex] = (first, True)

    # Index outgoing edges by position so parallel feeds remain distinct.
    for index, target in enumerate(outgoing[hub]):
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
        if vertex[0] == "hub" and len(targets) >= 2 and _has_immediate_fork(outgoing, vertex)
    }
    reaches_selected: dict[Vertex, bool] = {}
    for vertex in reversed(outgoing):
        targets = outgoing[vertex]
        reaches_selected[vertex] = any(
            target in selected or reaches_selected[target] for target in targets
        )
        if vertex[0] == "hub" and len(targets) >= 2 and reaches_selected[vertex]:
            selected.add(vertex)
    return frozenset(vertex[1] for vertex in selected)


def compute_min_conditioning_set(framework: DeCAF, result: EvaluationResult) -> frozenset[str]:
    """Find the unique least structural conditioning set from a per-hub result.

    Immediate forks are mandatory. Any hub that branches and can reach a
    mandatory hub is also forced by the conditioning laws. The passes over
    the reduced multigraph take O(|H| * N) time and O(N) extra space.
    """
    return _min_conditioning_set(reduced_macro_graph(framework, result))


def _check_hubs(graph: MacroGraph, hubs: Iterable[str]) -> frozenset[str]:
    selected = frozenset(hubs)
    if not selected <= graph.hubs.keys():
        raise DecafError(f"unknown conditioning hubs: {sorted(selected - graph.hubs.keys())}")
    return selected


def conditioning_conditions(
    framework: DeCAF,
    result: EvaluationResult,
    hubs: Iterable[str],
) -> tuple[bool, bool]:
    """Check Definition 10(a) and (b) independently, including parallel paths."""
    graph = validate(framework)
    outgoing = _reduce(graph, result.hub_states)
    selected: frozenset[Vertex] = frozenset(("hub", hub) for hub in _check_hubs(graph, hubs))
    a = b = True
    for vertex in outgoing:
        if vertex[0] != "hub" or vertex in selected:
            continue
        counts, min_lengths = _paths(outgoing, vertex, selected)
        a = a and 2 not in counts.values()
        hits = selected & counts.keys()
        if hits:
            # Every path covers the reachable set iff even the shortest path
            # visits every reachable vertex. A DAG path never repeats a vertex.
            b = b and len(hits) == 1 and min_lengths[next(iter(hits))] == len(counts)
    return a, b


def is_conditioning_set(
    framework: DeCAF, result: EvaluationResult, hubs: Iterable[str]
) -> bool:
    return all(conditioning_conditions(framework, result, hubs))


def is_read_once(framework: DeCAF, result: EvaluationResult) -> bool:
    return not compute_fork_set(framework, result)


def _cone(graph: MacroGraph, hub: str) -> set[Vertex]:
    start: Vertex = ("hub", hub)
    seen = {start}
    stack = [start]
    while stack:
        for target in graph.outgoing[stack.pop()]:
            if target not in seen:
                seen.add(target)
                stack.append(target)
    return seen


def _components(
    cones: Mapping[str, set[Vertex]],
) -> Iterator[tuple[tuple[str, ...], dict[str, set[Vertex]]]]:
    seen: dict[Vertex, str] = {}
    parent = {hub: hub for hub in cones}

    def root(hub: str) -> str:
        while hub != parent[hub]:
            parent[hub] = parent[parent[hub]]
            hub = parent[hub]
        return hub

    for hub, cone in cones.items():
        for vertex in cone:
            owner = seen.setdefault(vertex, hub)
            parent[root(owner)] = root(hub)
    groups: dict[str, list[str]] = {}
    for hub in cones:
        groups.setdefault(root(hub), []).append(hub)
    for group in groups.values():
        yield tuple(group), {hub: cones[hub] for hub in group}


def _choose_subset(
    cones: Mapping[str, set[Vertex]],
    states: Mapping[str, HubState],
    budget: int,
) -> dict[str, set[Vertex]]:
    """Select the longest topological prefix whose component pass bound fits `budget`.

    Stopping at the first prefix exceeding `budget` guarantees nested selection
    (B1 <= B2 => K(B1) <= K(B2)), which pairs with precision monotonicity
    (Theorem 2(1)) for monotonic anytime refinement under increasing pass budgets.
    """
    widths = {hub: len(states[hub].worlds) for hub in cones}
    chosen: dict[str, set[Vertex]] = {}
    for hub, cone in cones.items():
        candidate = {**chosen, hub: cone}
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
    emitters: dict[str, Label],
    values: dict[str, Label],
    selected: frozenset[str] = frozenset(),
    count: int = 0,
    omitted: frozenset[Vertex] = frozenset(),
    traces: tuple[WorldTrace, ...] = (),
) -> EvaluationResult:
    states = {name: hub_state(hub, labels) for name, hub in graph.hubs.items()}
    display = labels.copy()
    for name, hub in graph.hubs.items():
        current = states[name]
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
        for kind, name in omitted
        if kind == "tree"
        for arg in graph.trees[name]
        if labels[arg] is Label.UNDEC
    )
    return EvaluationResult(
        labels,
        display,
        emitters,
        values,
        states,
        selected,
        count,
        bool(omitted),
        budget_undec,
        traces,
    )


def evaluate(framework: DeCAF) -> EvaluationResult:
    """Compute the unconditioned per-hub labelling (Definition 7)."""
    engine = _Engine(framework)
    state = engine.baseline()
    return _result(engine.graph, dict(state.labels), dict(state.emitters), dict(state.values))


def evaluate_conditioned(
    framework: DeCAF,
    conditioning_set: Iterable[str] | None = None,
    *,
    max_worlds: int | None = None,
    trace: bool = False,
) -> EvaluationResult:
    """Condition on the given hubs (the unique minimum conditioning set K_min when omitted).

    The optional global budget counts completed component passes. A nested
    topological prefix whose baseline component-product sum fits the budget is
    selected globally, guaranteeing K(B1) <= K(B2) for all B1 <= B2.
    """
    if max_worlds is not None and (type(max_worlds) is not int or max_worlds < 0):
        raise DecafError("max_worlds must be a non-negative integer or None")
    engine = _Engine(framework)
    graph = engine.graph
    baseline = engine.baseline()
    requested = (
        _min_conditioning_set(_reduce(graph, baseline.hubs))
        if conditioning_set is None
        else _check_hubs(graph, conditioning_set)
    )
    labels, emitters, values = (
        dict(baseline.labels),
        dict(baseline.emitters),
        dict(baseline.values),
    )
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
    ordered_requested = sorted(requested, key=lambda hub_id: (depth[("hub", hub_id)], hub_id))
    requested_cones = {name: _cone(graph, name) for name in ordered_requested}
    selected_cones = (
        requested_cones
        if max_worlds is None
        else _choose_subset(requested_cones, baseline.hubs, max_worlds)
    )
    for hub, cone in requested_cones.items():
        if hub not in selected_cones:
            omitted.update(cone)
    for subgroup, subcones in _components(selected_cones):
        chosen = frozenset(subgroup)
        used.update(chosen)
        cone = set().union(*subcones.values())
        order = tuple(sorted(cone, key=position.__getitem__))
        consensus: tuple[dict[str, Label], dict[str, Label], dict[str, Label]] = (
            {},
            {},
            {},
        )
        for i, run in enumerate(engine.sweep(order, chosen, baseline)):
            label_run = run.labels.maps[0]
            emitter_run = run.emitters.maps[0]
            value_run = run.values.maps[0]
            for output, source in zip(
                consensus, (label_run, emitter_run, value_run), strict=True
            ):
                _merge(output, source, i == 0)
            if trace:
                traces.append(
                    WorldTrace(
                        run.choices, label_run, emitter_run, value_run, run.hubs.maps[0]
                    )
                )
            count += 1
        labels.update(consensus[0])
        emitters.update(consensus[1])
        values.update(consensus[2])
    return _result(
        graph,
        labels,
        emitters,
        values,
        frozenset(used),
        count,
        frozenset(omitted),
        tuple(traces),
    )
