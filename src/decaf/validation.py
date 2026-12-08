"""Static well-formedness, 3-side Border Law, and macro-multigraph builder (DeCAF v0.7.0)."""

from __future__ import annotations

from collections import deque
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from math import isfinite
from types import MappingProxyType
from typing import Literal

from .errors import WellFormednessError
from .types import (
    ArgId,
    AttackEdge,
    ChoiceHub,
    CompositeGate,
    CompositeTemplate,
    DeCAF,
    EntryKind,
    HubGate,
    HubId,
    HubTemplate,
    Record,
    RecordGate,
    RecordId,
    RecordScope,
    RecordTemplate,
)

__all__ = ["MacroGraph", "Vertex", "validate"]

Vertex = tuple[Literal["record", "gate", "hub", "tree"], str]


@dataclass(frozen=True, slots=True)
class MacroGraph:
    extended_attacks: tuple[AttackEdge, ...]
    trees: Mapping[ArgId, tuple[ArgId, ...]]
    tree_of: Mapping[ArgId, ArgId]
    records: Mapping[RecordId, Record]
    record_gates: Mapping[ArgId, RecordGate]
    composites: Mapping[ArgId, CompositeGate]
    choice_hubs: Mapping[HubId, ChoiceHub]
    hub_gates: Mapping[ArgId, HubGate]
    outgoing: Mapping[Vertex, tuple[Vertex, ...]]
    topological_order: tuple[Vertex, ...]
    records_side: frozenset[Vertex]
    record_has_active_gates: frozenset[RecordId]
    record_has_history_gates: frozenset[RecordId]

    @property
    def reply_forest_side(self) -> frozenset[Vertex]:
        return frozenset(self.outgoing) - self.records_side

    @property
    def all_gates(self) -> frozenset[ArgId]:
        return frozenset(self.record_gates) | frozenset(self.composites) | frozenset(self.hub_gates)


def _finite_number(value: object) -> bool:
    return (
        type(value) is int
        or isinstance(value, Fraction)
        or (type(value) is float and isfinite(value))
    )


def _validate_composite(
    gate: CompositeGate,
    record_gates: Mapping[ArgId, RecordGate],
    composites: Mapping[ArgId, CompositeGate],
) -> None:
    if not isinstance(gate.template, CompositeTemplate):
        raise WellFormednessError(f"composite {gate.id!r} has an unknown template")
    inputs = set(gate.inputs)
    if not inputs or len(inputs) != len(gate.inputs):
        raise WellFormednessError(f"composite {gate.id!r} needs distinct non-empty inputs")
    for inp in inputs:
        if inp == gate.id or (inp not in record_gates and inp not in composites):
            raise WellFormednessError(
                f"composite {gate.id!r} input {inp!r} must be another RecordGate or CompositeGate"
            )
    if gate.template is CompositeTemplate.WSUM:
        if set(gate.weights) != inputs or not _finite_number(gate.threshold):
            raise WellFormednessError(
                f"WSUM composite {gate.id!r} needs weights for every input and a finite threshold"
            )
        if any(not _finite_number(weight) or weight < 0 for weight in gate.weights.values()):
            raise WellFormednessError(
                f"WSUM composite {gate.id!r} requires finite non-negative weights"
            )
    elif gate.template is CompositeTemplate.AT_LEAST:
        if gate.weights or type(gate.threshold) is not int:
            raise WellFormednessError(
                f"AT_LEAST composite {gate.id!r} needs an integer threshold"
            )
    elif gate.weights or gate.threshold is not None:
        raise WellFormednessError(f"composite {gate.id!r} has unexpected threshold parameters")


def _validate_hub_gate(gate: HubGate, choice_hubs: Mapping[HubId, ChoiceHub]) -> None:
    if not isinstance(gate.template, HubTemplate):
        raise WellFormednessError(f"hub gate {gate.id!r} has an unknown template")
    if gate.source_hub not in choice_hubs:
        raise WellFormednessError(f"hub gate {gate.id!r} references unknown hub {gate.source_hub!r}")
    hub = choice_hubs[gate.source_hub]
    if not set(gate.beta).issubset(hub.options):
        raise WellFormednessError(f"hub gate {gate.id!r} beta has key outside its source hub")
    if any(type(val) is not bool for val in gate.beta.values()):
        raise WellFormednessError(
            f"hub gate {gate.id!r} beta values must be strictly bool (no value links)"
        )


def _extended_forest(
    arguments: frozenset[ArgId],
    attacks: tuple[AttackEdge, ...],
    hub_gate_links: tuple[AttackEdge, ...],
    distinguished_roots: frozenset[ArgId],
    pending_locks: frozenset[ArgId],
) -> tuple[dict[ArgId, tuple[ArgId, ...]], dict[ArgId, ArgId]]:
    arcs = {(edge.source, edge.target): edge for edge in attacks}
    if len(arcs) != len(attacks):
        raise WellFormednessError("Forest law: duplicate directed attack")
    neighbours: dict[ArgId, list[ArgId]] = {arg: [] for arg in arguments}
    mutual_neighbours: dict[ArgId, list[ArgId]] = {arg: [] for arg in arguments}
    directed_non_mutual: list[tuple[ArgId, ArgId]] = []
    pairs: set[frozenset[ArgId]] = set()
    for edge in (*attacks, *hub_gate_links):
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
        roots_in_tree = 0
        for arg in members:
            if arg in distinguished_roots:
                roots_in_tree += 1
                if cluster_out[cluster_of[arg]] != 0:
                    raise WellFormednessError(
                        f"Channel law: distinguished root {arg!r} cannot have outgoing attacks"
                    )
            if arg in pending_locks and cluster_out[cluster_of[arg]] != 0:
                raise WellFormednessError(
                    f"Channel law: pending lock {arg!r} cannot have outgoing one-way attacks"
                )
        if roots_in_tree > 1:
            raise WellFormednessError(
                "Channel law: an extended reply tree holds at most one distinguished root"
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
    """Validate DeCAF v0.7.0 Layer 1 invariants and build MacroGraph."""
    arguments = framework.arguments
    records = {rec.id: rec for rec in framework.records}
    record_gates = {gate.id: gate for gate in framework.record_gates}
    composites = {gate.id: gate for gate in framework.composites}
    choice_hubs = {hub.id: hub for hub in framework.choice_hubs}
    hub_gates = {gate.id: gate for gate in framework.hub_gates}

    if (
        len(records) != len(framework.records)
        or len(record_gates) != len(framework.record_gates)
        or len(composites) != len(framework.composites)
        or len(choice_hubs) != len(framework.choice_hubs)
        or len(hub_gates) != len(framework.hub_gates)
    ):
        raise WellFormednessError("duplicate record, gate, composite, or choice hub id")

    # Enforce disjoint IDs across containers and gate categories.
    if records.keys() & choice_hubs.keys():
        raise WellFormednessError("record and choice hub ids must be disjoint")
    gate_sets = (record_gates.keys(), composites.keys(), hub_gates.keys())
    all_gate_ids = record_gates.keys() | composites.keys() | hub_gates.keys()
    if len(all_gate_ids) != sum(len(s) for s in gate_sets):
        raise WellFormednessError("gate ids must be disjoint across RecordGate/Composite/HubGate")
    if not all_gate_ids <= arguments:
        raise WellFormednessError("every gate id must belong to framework.arguments")
    if all_gate_ids & (records.keys() | choice_hubs.keys()):
        raise WellFormednessError("gate ids must be disjoint from record and choice hub ids")
    if not framework.argument_types.keys() <= arguments:
        raise WellFormednessError("argument_types supplied for unknown argument")
    for owner, refs in framework.template_refs.items():
        if owner not in arguments or any(ref not in arguments for ref in refs.values()):
            raise WellFormednessError("template_refs references unknown argument")

    arcs = {(edge.source, edge.target): edge for edge in framework.attacks}
    if len(arcs) != len(framework.attacks):
        raise WellFormednessError("Forest law: duplicate directed attack")

    # Validate Records: unique (variable, subject) when set, valid ranks, Inquiry locks, bars.
    var_subj_seen: set[tuple[str, str]] = set()
    record_member_owner: dict[ArgId, RecordId] = {}
    pending_locks: set[ArgId] = set()
    for rec in records.values():
        if (rec.variable is None) != (rec.subject is None):
            raise WellFormednessError(
                f"record {rec.id!r} must set both variable and subject or neither"
            )
        if rec.variable is not None and rec.subject is not None:
            key = (rec.variable, rec.subject)
            if key in var_subj_seen:
                raise WellFormednessError(f"duplicate record key (variable, subject)={key!r}")
            var_subj_seen.add(key)

        entry_ranks: set[Fraction] = set()
        for entry in rec.entries:
            if entry.arg_id not in arguments or entry.arg_id in all_gate_ids:
                raise WellFormednessError(
                    f"record {rec.id!r} entry {entry.arg_id!r} must be a non-gate argument"
                )
            if entry.arg_id in record_member_owner or entry.arg_id in pending_locks:
                raise WellFormednessError(f"duplicate record member {entry.arg_id!r}")
            record_member_owner[entry.arg_id] = rec.id
            entry_ranks.add(entry.rank)
            if entry.kind is EntryKind.INQUIRY:
                lock = entry.pending_lock
                if (
                    lock is None
                    or lock not in arguments
                    or lock == entry.arg_id
                    or lock in all_gate_ids
                    or lock in record_member_owner
                    or lock in pending_locks
                ):
                    raise WellFormednessError(
                        f"inquiry {entry.arg_id!r} needs a distinct non-gate pending_lock"
                    )
                fwd = arcs.get((entry.arg_id, lock))
                rev = arcs.get((lock, entry.arg_id))
                if not (fwd is not None and fwd.mutual and rev is not None and rev.mutual):
                    raise WellFormednessError(
                        f"inquiry {entry.arg_id!r} requires mutual rebut with {lock!r}"
                    )
                pending_locks.add(lock)
            elif entry.pending_lock is not None:
                raise WellFormednessError(
                    f"non-inquiry entry {entry.arg_id!r} cannot carry pending_lock"
                )

        for bar in rec.supersedes:
            if bar.arg_id not in arguments or bar.arg_id in all_gate_ids:
                raise WellFormednessError(
                    f"record {rec.id!r} supersede bar {bar.arg_id!r} must be a non-gate argument"
                )
            if bar.arg_id in record_member_owner or bar.arg_id in pending_locks:
                raise WellFormednessError(f"duplicate record member {bar.arg_id!r}")
            if bar.rank in entry_ranks:
                raise WellFormednessError(
                    f"supersede bar {bar.arg_id!r} rank {bar.rank} collides with an entry rank"
                )
            if not any(entry.rank > bar.rank for entry in rec.entries):
                raise WellFormednessError(
                    f"supersede bar {bar.arg_id!r} has no entry with rank > {bar.rank}"
                )
            record_member_owner[bar.arg_id] = rec.id

    # Validate Choice Hubs (no E, no beta, distinct non-gate non-record roots).
    hub_option_owner: dict[ArgId, HubId] = {}
    for hub in choice_hubs.values():
        options = set(hub.options)
        if not hub.hub_type or not options or len(options) != len(hub.options):
            raise WellFormednessError(f"choice hub {hub.id!r} needs a type and distinct options")
        if any(
            framework.argument_types.get(arg, hub.hub_type) != hub.hub_type for arg in options
        ):
            raise WellFormednessError(f"choice hub {hub.id!r} has a mismatched option type")
        if (
            not options <= arguments
            or options & all_gate_ids
            or options & record_member_owner.keys()
            or options & pending_locks
            or options & hub_option_owner.keys()
        ):
            raise WellFormednessError(
                f"choice hub {hub.id!r} options must be distinct Reply Forest roots"
            )
        hub_option_owner.update(dict.fromkeys(options, hub.id))

    # Validate gates.
    record_has_active: set[RecordId] = set()
    record_has_history: set[RecordId] = set()
    for rg in record_gates.values():
        if rg.record_id not in records:
            raise WellFormednessError(
                f"record gate {rg.id!r} references unknown record {rg.record_id!r}"
            )
        if not isinstance(rg.scope, RecordScope) or not isinstance(rg.template, RecordTemplate):
            raise WellFormednessError(f"record gate {rg.id!r} has invalid scope or template")
        if rg.scope is RecordScope.ACTIVE:
            record_has_active.add(rg.record_id)
        else:
            record_has_history.add(rg.record_id)
    for cg in composites.values():
        _validate_composite(cg, record_gates, composites)
    for hg in hub_gates.values():
        _validate_hub_gate(hg, choice_hubs)

    # Validate reliances and outgoing gate edges.
    if len(set(framework.reliances)) != len(framework.reliances):
        raise WellFormednessError("Forest law: duplicate reliance")
    hub_gate_links: list[AttackEdge] = []
    records_gate_reliances: list[tuple[ArgId, ArgId]] = []
    for rel in framework.reliances:
        if rel.target not in arguments:
            raise WellFormednessError(f"reliance target {rel.target!r} is unknown")
        if rel.source in hub_gates:
            hub_gate_links.append(AttackEdge(rel.source, rel.target))
        elif rel.source in record_gates or rel.source in composites:
            records_gate_reliances.append((rel.source, rel.target))
        else:
            raise WellFormednessError(
                f"Channel law: reliance source {rel.source!r} must be a RecordGate, "
                "CompositeGate, or HubGate"
            )

    distinguished_roots = frozenset(
        record_member_owner.keys()
        | record_gates.keys()
        | composites.keys()
        | hub_option_owner.keys()
    )
    extended = framework.attacks + tuple(hub_gate_links)
    hub_gate_exits = dict.fromkeys(hub_gates, 0)
    for edge in extended:
        if edge.source in distinguished_roots and not edge.mutual:
            raise WellFormednessError(
                f"Channel law: {edge.source!r} is a root and cannot make a one-way attack"
            )
        if edge.source in hub_gates:
            if edge.mutual:
                raise WellFormednessError("Channel law: a HubGate cannot make a mutual attack")
            hub_gate_exits[edge.source] += 1
        if (edge.source in record_gates or edge.source in composites) and not edge.mutual:
            raise WellFormednessError(
                "Channel law: RecordGates and CompositeGates emit reliances only, not attacks"
            )
    if any(count != 1 for count in hub_gate_exits.values()):
        raise WellFormednessError("Channel law: every HubGate needs exactly one outgoing edge")

    trees, tree_of = _extended_forest(
        arguments,
        framework.attacks,
        tuple(hub_gate_links),
        distinguished_roots,
        frozenset(pending_locks),
    )

    # Build MacroGraph with preserved parallel feed multiplicities.
    # Every extended reply tree has macro out-degree <= 1 (Lemma A.1);
    # 1-to-many fan-out happens exclusively at ("record", _), ("gate", _), and ("hub", _).
    outgoing: dict[Vertex, list[Vertex]] = {("tree", root): [] for root in trees}
    outgoing.update({("record", rec_id): [] for rec_id in records})
    outgoing.update({("gate", rg_id): [] for rg_id in record_gates})
    outgoing.update({("gate", cg_id): [] for cg_id in composites})
    outgoing.update({("hub", hub_id): [] for hub_id in choice_hubs})

    records_side: set[Vertex] = {("record", rec_id) for rec_id in records}
    records_side.update(("gate", rg_id) for rg_id in record_gates)
    records_side.update(("gate", cg_id) for cg_id in composites)
    for arg, rec_id in record_member_owner.items():
        tree_v: Vertex = ("tree", tree_of[arg])
        outgoing[tree_v].append(("record", rec_id))
        records_side.add(tree_v)
    for rg in record_gates.values():
        tree_v = ("tree", tree_of[rg.id])
        outgoing[("record", rg.record_id)].append(tree_v)
        outgoing[tree_v].append(("gate", rg.id))
        records_side.add(tree_v)
    for cg in composites.values():
        tree_v = ("tree", tree_of[cg.id])
        records_side.add(tree_v)
        for inp in cg.inputs:
            outgoing[("gate", inp)].append(tree_v)
        outgoing[tree_v].append(("gate", cg.id))
    for source_gate, target_arg in records_gate_reliances:
        outgoing[("gate", source_gate)].append(("tree", tree_of[target_arg]))

    for arg, hub_id in hub_option_owner.items():
        outgoing[("tree", tree_of[arg])].append(("hub", hub_id))
    for hg in hub_gates.values():
        outgoing[("hub", hg.source_hub)].append(("tree", tree_of[hg.id]))

    # Border Law: nothing on the Reply Forest Side feeds the Records Side.
    for vertex, targets in outgoing.items():
        if vertex not in records_side and any(target in records_side for target in targets):
            raise WellFormednessError(
                "Border law: edge from Reply Forest Side into Records Side"
            )
        if (
            vertex in records_side
            and vertex[0] != "gate"
            and any(t not in records_side for t in targets)
        ):
            raise WellFormednessError(
                "Border law: only RecordGates and CompositeGates cross to Reply Forest"
            )

    return MacroGraph(
        extended,
        MappingProxyType(trees),
        MappingProxyType(tree_of),
        MappingProxyType(records),
        MappingProxyType(record_gates),
        MappingProxyType(composites),
        MappingProxyType(choice_hubs),
        MappingProxyType(hub_gates),
        MappingProxyType({source: tuple(targets) for source, targets in outgoing.items()}),
        _topological(outgoing),
        frozenset(records_side),
        frozenset(record_has_active),
        frozenset(record_has_history),
    )
