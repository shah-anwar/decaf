"""Build the extended forest and the Definition 4 directed multigraph."""

from __future__ import annotations

from collections import deque
from collections.abc import Mapping
from dataclasses import dataclass
from math import isfinite
from types import MappingProxyType
from typing import Literal

from .errors import WellFormednessError
from .types import ArgId, AttackEdge, DeCAF, DependencyTemplate, Gate, Hub, HubId, HubTemplate

__all__ = ["MacroGraph", "Vertex", "validate"]

Vertex = tuple[Literal["hub", "tree"], str]


@dataclass(frozen=True, slots=True)
class MacroGraph:
    extended_attacks: tuple[AttackEdge, ...]
    trees: Mapping[ArgId, tuple[ArgId, ...]]
    tree_of: Mapping[ArgId, ArgId]
    hubs: Mapping[HubId, Hub]
    gates: Mapping[ArgId, Gate]
    one_hubs: Mapping[ArgId, HubId]
    outgoing: Mapping[Vertex, tuple[Vertex, ...]]
    topological_order: tuple[Vertex, ...]
    dependency_side: frozenset[Vertex]

    @property
    def reply_forest_side(self) -> frozenset[Vertex]:
        return frozenset(self.outgoing) - self.dependency_side


def _finite_number(value: object) -> bool:
    return type(value) is int or (type(value) is float and isfinite(value))


def _validate_gate(gate: Gate, hubs: Mapping[HubId, Hub]) -> None:
    if isinstance(gate.template, HubTemplate):
        if gate.source_hub is None or gate.source_hub not in hubs:
            raise WellFormednessError(f"gate {gate.id!r} has an invalid source hub")
        source = hubs[gate.source_hub]
        if gate.dependencies or gate.weights or gate.threshold is not None:
            raise WellFormednessError(f"hub gate {gate.id!r} has dependency parameters")
        if not set(gate.beta).issubset(source.options):
            raise WellFormednessError(f"gate {gate.id!r} beta has a key outside its source hub")
        for target in gate.beta.values():
            if not isinstance(target, bool) and (
                not isinstance(target, str)
                or target not in hubs
                or not hubs[target].is_dependency
            ):
                raise WellFormednessError(
                    f"gate {gate.id!r} beta must name a dependency hub or bool"
                )
        return

    if not isinstance(gate.template, DependencyTemplate):
        raise WellFormednessError(f"gate {gate.id!r} has an unknown template")
    if gate.source_hub is not None or gate.beta:
        raise WellFormednessError(f"dependency gate {gate.id!r} has hub parameters")
    inputs = set(gate.dependencies)
    if (
        len(inputs) < 2
        or len(inputs) != len(gate.dependencies)
        or any(hub_id not in hubs or not hubs[hub_id].is_dependency for hub_id in inputs)
    ):
        raise WellFormednessError(f"gate {gate.id!r} needs at least two distinct dependency hubs")
    if gate.template is DependencyTemplate.WSUM:
        if set(gate.weights) != inputs or not _finite_number(gate.threshold):
            raise WellFormednessError(
                f"WSUM gate {gate.id!r} needs weights and a finite threshold"
            )
        if any(not _finite_number(weight) or weight < 0 for weight in gate.weights.values()):
            raise WellFormednessError(
                f"WSUM gate {gate.id!r} requires finite non-negative weights"
            )
    elif gate.template is DependencyTemplate.AT_LEAST:
        if gate.weights or type(gate.threshold) is not int:
            raise WellFormednessError(f"AT_LEAST gate {gate.id!r} needs an integer threshold")
    elif gate.weights or gate.threshold is not None:
        raise WellFormednessError(f"gate {gate.id!r} has unexpected threshold parameters")


def _extended_forest(
    arguments: frozenset[ArgId],
    attacks: tuple[AttackEdge, ...],
    gate_links: tuple[AttackEdge, ...],
    membership: Mapping[ArgId, HubId],
) -> tuple[dict[ArgId, tuple[ArgId, ...]], dict[ArgId, ArgId]]:
    arcs = {(edge.source, edge.target): edge for edge in attacks}
    if len(arcs) != len(attacks):
        raise WellFormednessError("Forest law: duplicate directed attack")
    neighbours: dict[ArgId, list[ArgId]] = {arg: [] for arg in arguments}
    mutual_neighbours: dict[ArgId, list[ArgId]] = {arg: [] for arg in arguments}
    directed_non_mutual: list[tuple[ArgId, ArgId]] = []
    pairs: set[frozenset[ArgId]] = set()
    for edge in (*attacks, *gate_links):
        source, target = edge.source, edge.target
        if source not in arguments or target not in arguments or source == target:
            raise WellFormednessError(f"Forest law: invalid edge {source!r} -> {target!r}")
        reverse = arcs.get((target, source))
        if edge.mutual != (reverse is not None and reverse.mutual):
            raise WellFormednessError("Forest law: mutual attacks require two marked arcs")
        if not edge.mutual:
            directed_non_mutual.append((source, target))
        pair = frozenset((source, target))
        if pair in pairs:
            if not edge.mutual:
                raise WellFormednessError("Forest law: parallel reply or gate-reliance edges")
            continue
        pairs.add(pair)
        neighbours[source].append(target)
        neighbours[target].append(source)
        if edge.mutual:
            mutual_neighbours[source].append(target)
            mutual_neighbours[target].append(source)

    # Contract mutual-rebut clusters: a rooted directional reply tree has at most
    # one outgoing non-mutual attack per mutual cluster, giving a unique sink cluster.
    cluster_of: dict[ArgId, ArgId] = {}
    for arg in sorted(arguments):
        if arg in cluster_of:
            continue
        cluster_of[arg] = arg
        stack = [arg]
        while stack:
            current = stack.pop()
            for nb in mutual_neighbours[current]:
                if nb not in cluster_of:
                    cluster_of[nb] = arg
                    stack.append(nb)

    cluster_out: dict[ArgId, int] = dict.fromkeys(set(cluster_of.values()), 0)
    for source, _target in directed_non_mutual:
        cluster_out[cluster_of[source]] += 1
        if cluster_out[cluster_of[source]] > 1:
            raise WellFormednessError(
                "Forest law: extended reply tree is not directionally rooted"
            )

    tree_of: dict[ArgId, ArgId] = {}
    trees: dict[ArgId, tuple[ArgId, ...]] = {}
    for root in sorted(arguments):
        if root in tree_of:
            continue
        tree_of[root] = root
        members = [root]
        degree = 0
        for arg in members:
            degree += len(neighbours[arg])
            for neighbour in neighbours[arg]:
                if neighbour not in tree_of:
                    tree_of[neighbour] = root
                    members.append(neighbour)
        if degree != 2 * (len(members) - 1):
            raise WellFormednessError("Forest law: cycle in the extended reply forest")
        for arg in members:
            if arg in membership and cluster_out[cluster_of[arg]] != 0:
                raise WellFormednessError(
                    "Channel law: options and exhaustiveness must lie at the root of their tree"
                )
        trees[root] = tuple(members)
    return trees, tree_of


def _topological(outgoing: Mapping[Vertex, list[Vertex]]) -> tuple[Vertex, ...]:
    indegree = dict.fromkeys(outgoing, 0)
    for targets in outgoing.values():
        for target in targets:
            indegree[target] += 1
    ready = deque(vertex for vertex, degree in indegree.items() if degree == 0)
    order = []
    while ready:
        vertex = ready.popleft()
        order.append(vertex)
        for target in outgoing[vertex]:
            indegree[target] -= 1
            if indegree[target] == 0:
                ready.append(target)
    if len(order) != len(outgoing):
        raise WellFormednessError("Acyclic flow: cycle in the macro-graph")
    return tuple(order)


def validate(framework: DeCAF) -> MacroGraph:
    """Validate Definitions 3–4 and return indexed topology with feed multiplicity."""
    arguments = framework.arguments
    hubs = {hub.id: hub for hub in framework.hubs}
    gates = {gate.id: gate for gate in framework.gates}
    if len(hubs) != len(framework.hubs) or len(gates) != len(framework.gates):
        raise WellFormednessError("duplicate hub or gate id")
    if not gates.keys() <= arguments or gates.keys() & hubs.keys():
        raise WellFormednessError(
            "gates must be arguments with unambiguous reliance source ids"
        )
    if not framework.argument_types.keys() <= arguments:
        raise WellFormednessError("argument type supplied for an unknown argument")

    membership: dict[ArgId, HubId] = {}
    one_hubs: dict[ArgId, HubId] = {}
    for hub in hubs.values():
        options = set(hub.options)
        if not hub.hub_type or not options or len(options) != len(hub.options):
            raise WellFormednessError(f"hub {hub.id!r} needs a type and distinct options")
        if any(
            framework.argument_types.get(arg, hub.hub_type) != hub.hub_type for arg in options
        ):
            raise WellFormednessError(f"hub {hub.id!r} has a mismatched option type")
        if hub.beta is not None and (
            hub.beta.keys() != options
            or any(type(value) is not bool for value in hub.beta.values())
        ):
            raise WellFormednessError(f"dependency hub {hub.id!r} needs a total Boolean beta")
        if hub.is_one_hub:
            one_hubs[hub.options[0]] = hub.id
        epsilon = hub.exhaustiveness
        if (len(options) >= 2) != (epsilon is not None):
            raise WellFormednessError(f"hub {hub.id!r} has invalid or missing exhaustiveness")
        if epsilon is not None:
            if epsilon in options:
                raise WellFormednessError("exhaustiveness must be distinct from options")
            options.add(epsilon)
        if not options <= arguments or options & membership.keys() or options & gates.keys():
            raise WellFormednessError(
                "options and exhaustiveness must be distinct non-gate arguments"
            )
        membership.update(dict.fromkeys(options, hub.id))

    for gate in gates.values():
        _validate_gate(gate, hubs)
    gate_links = []
    emitter_feeds = []
    if len(set(framework.reliances)) != len(framework.reliances):
        raise WellFormednessError("Forest law: duplicate reliance")
    for reliance in framework.reliances:
        if reliance.target not in arguments:
            raise WellFormednessError("reliance has an unknown target")
        if reliance.source in gates:
            gate_links.append(AttackEdge(reliance.source, reliance.target))
        elif reliance.source in hubs and hubs[reliance.source].is_dependency:
            emitter_feeds.append(reliance)
        else:
            raise WellFormednessError("Channel law: reliance source must be an emitter or gate")

    extended = framework.attacks + tuple(gate_links)
    exits = dict.fromkeys(gates, 0)
    for edge in extended:
        if edge.source in membership and not edge.mutual:
            raise WellFormednessError("Channel law: options and exhaustiveness must be roots")
        if edge.source in gates:
            if edge.mutual:
                raise WellFormednessError("Channel law: a gate cannot make a mutual attack")
            exits[edge.source] += 1
    if any(count != 1 for count in exits.values()):
        raise WellFormednessError("Channel law: each gate needs exactly one outgoing edge")
    trees, tree_of = _extended_forest(arguments, framework.attacks, tuple(gate_links), membership)

    outgoing: dict[Vertex, list[Vertex]] = {("tree", root): [] for root in trees}
    outgoing.update({("hub", hub): [] for hub in hubs})
    dependency_side: set[Vertex] = {
        ("hub", hub.id) for hub in hubs.values() if hub.is_dependency
    }
    for arg, hub_id in membership.items():
        tree: Vertex = ("tree", tree_of[arg])
        if outgoing[tree]:
            raise WellFormednessError(
                "Channel law: a tree contains multiple options or exhaustiveness arguments"
            )
        hub_vertex: Vertex = ("hub", hub_id)
        outgoing[tree].append(hub_vertex)
        if hub_vertex in dependency_side:
            dependency_side.add(tree)
    for reliance in emitter_feeds:
        outgoing[("hub", reliance.source)].append(("tree", tree_of[reliance.target]))
    for gate in gates.values():
        target: Vertex = ("tree", tree_of[gate.id])
        if gate.source_hub is not None:
            outgoing[("hub", gate.source_hub)].append(target)
            for source in gate.beta.values():
                if isinstance(source, str):
                    outgoing[("hub", source)].append(target)
        else:
            for hub_id in gate.dependencies:
                outgoing[("hub", hub_id)].append(target)
    for vertex, targets in outgoing.items():
        if vertex not in dependency_side and any(
            target in dependency_side for target in targets
        ):
            raise WellFormednessError(
                "Border law: feed from Reply Forest Side to Dependency Side"
            )

    return MacroGraph(
        extended,
        MappingProxyType(trees),
        MappingProxyType(tree_of),
        MappingProxyType(hubs),
        MappingProxyType(gates),
        MappingProxyType(one_hubs),
        MappingProxyType({source: tuple(targets) for source, targets in outgoing.items()}),
        _topological(outgoing),
        frozenset(dependency_side),
    )
