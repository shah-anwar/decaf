"""Pure-Dung flattening and independent grounded and preferred labellings."""

from __future__ import annotations

from collections import deque
from collections.abc import Hashable, Iterable, Mapping
from dataclasses import dataclass
from typing import TypeVar

from .errors import DecafError
from .types import DeCAF, DependencyTemplate, Label
from .validation import validate

__all__ = ["DungAF", "flatten", "grounded", "preferred_extensions", "sceptical_preferred"]

_Node = TypeVar("_Node", bound=Hashable)


@dataclass(frozen=True, slots=True)
class DungAF:
    arguments: frozenset[str]
    attacks: frozenset[tuple[str, str]]

    def __post_init__(self) -> None:
        object.__setattr__(self, "arguments", frozenset(self.arguments))
        object.__setattr__(self, "attacks", frozenset(self.attacks))
        if any(a not in self.arguments or b not in self.arguments for a, b in self.attacks):
            raise DecafError("Dung attack has an unknown endpoint")


def flatten(framework: DeCAF) -> DungAF:
    """Apply Definition 6 to the 1-Hub, Boolean dependency-gate fragment."""
    graph = validate(framework)
    if any(not hub.is_one_hub for hub in framework.hubs):
        raise DecafError("flattening requires every hub to be a 1-Hub")
    arguments = set(framework.arguments)
    attacks = {(edge.source, edge.target) for edge in framework.attacks}

    def fresh(base: str) -> str:
        name = base
        while name in arguments:
            name += "#"
        arguments.add(name)
        return name

    negative = {arg: fresh(f"¬{arg}") for arg in graph.one_hubs}
    attacks.update(negative.items())
    for reliance in framework.reliances:
        if reliance.source in graph.gates:
            helper = fresh(f"¬{reliance.source}")
            attacks.add((reliance.source, helper))
        else:
            helper = negative[graph.hubs[reliance.source].options[0]]
        attacks.add((helper, reliance.target))

    for gate in framework.gates:
        dep_args = [graph.hubs[hub_id].options[0] for hub_id in gate.dependencies]
        match gate.template:
            case DependencyTemplate.DEP_ALL:
                attacks.update((negative[arg], gate.id) for arg in dep_args)
            case DependencyTemplate.DEP_ANY:
                helper = fresh(f"none({gate.id})")
                attacks.update((arg, helper) for arg in dep_args)
                attacks.add((helper, gate.id))
            case DependencyTemplate.DEP_NONE:
                attacks.update((arg, gate.id) for arg in dep_args)
            case _:
                raise DecafError("flattening requires DEP_ALL, DEP_ANY, or DEP_NONE gates")
    return DungAF(frozenset(arguments), frozenset(attacks))


def _grounded_with_ranks(
    arguments: Iterable[_Node],
    attacks: Iterable[tuple[_Node, _Node]],
    fixed: Mapping[_Node, Label] | None = None,
) -> tuple[dict[_Node, Label], dict[_Node, int]]:
    """Linear BFS worklist returning grounded labels and well-founded justification ranks."""
    outgoing: dict[_Node, list[_Node]] = {arg: [] for arg in arguments}
    remaining = dict.fromkeys(outgoing, 0)
    for source, target in attacks:
        outgoing[source].append(target)
        remaining[target] += 1
    labels = dict(fixed) if fixed is not None else {}
    ranks: dict[_Node, int] = {
        arg: 0 for arg, label in labels.items() if label is not Label.UNDEC
    }
    max_attacker_rank: dict[_Node, int] = dict.fromkeys(outgoing, 0)
    for arg, count in remaining.items():
        if count == 0 and arg not in labels:
            labels[arg] = Label.IN
            ranks[arg] = 0
    ready = deque(arg for arg, label in labels.items() if label is not Label.UNDEC)
    while ready:
        arg = ready.popleft()
        rank = ranks[arg]
        for target in outgoing[arg]:
            if target in labels:
                continue
            if labels[arg] is Label.IN:
                labels[target] = Label.OUT
                ranks[target] = rank + 1
                ready.append(target)
            else:
                if rank > max_attacker_rank[target]:
                    max_attacker_rank[target] = rank
                remaining[target] -= 1
                if remaining[target] == 0:
                    labels[target] = Label.IN
                    ranks[target] = max_attacker_rank[target] + 1
                    ready.append(target)
    return {arg: labels.get(arg, Label.UNDEC) for arg in outgoing}, ranks


def _grounded(
    arguments: Iterable[_Node],
    attacks: Iterable[tuple[_Node, _Node]],
    fixed: Mapping[_Node, Label] | None = None,
) -> dict[_Node, Label]:
    """Linear worklist for the least grounded fixpoint with fixed external leaves."""
    labels, _ = _grounded_with_ranks(arguments, attacks, fixed)
    return labels


def grounded(framework: DungAF) -> dict[str, Label]:
    return _grounded(framework.arguments, framework.attacks)


def preferred_extensions(framework: DungAF) -> tuple[frozenset[str], ...]:
    """Enumerate inclusion-maximal admissible sets of a finite Dung AF."""
    labels = grounded(framework)
    accepted = frozenset(arg for arg, label in labels.items() if label is Label.IN)
    nodes = sorted(arg for arg, label in labels.items() if label is Label.UNDEC)
    index = {arg: 1 << i for i, arg in enumerate(nodes)}
    incoming = [0] * len(nodes)
    outgoing = [0] * len(nodes)
    for source, target in framework.attacks:
        if source in index and target in index:
            outgoing[index[source].bit_length() - 1] |= index[target]
            incoming[index[target].bit_length() - 1] |= index[source]

    # In the grounded-undecided subframework, decided attackers are OUT and
    # already defended against. Every preferred extension includes the grounded IN set.
    maximal: list[int] = []
    stack = [((1 << len(nodes)) - 1, 0, 0, 0)]
    while stack:
        remaining, chosen, attackers, attacked = stack.pop()
        # An undefeated attacker needs a defender among the remaining candidates.
        unanswered = attackers & ~attacked
        while unanswered:
            attacker = unanswered & -unanswered
            if not incoming[attacker.bit_length() - 1] & remaining:
                break
            unanswered ^= attacker
        if unanswered:
            continue
        if not remaining:
            if any(chosen & extension == chosen for extension in maximal):
                continue
            maximal = [ext for ext in maximal if chosen & ext != ext]
            maximal.append(chosen)
            continue
        bit = remaining & -remaining
        i = bit.bit_length() - 1
        remaining ^= bit
        stack.append((remaining, chosen, attackers, attacked))
        if not outgoing[i] & bit:
            conflicts = incoming[i] | outgoing[i]
            stack.append(
                (
                    remaining & ~conflicts,
                    chosen | bit,
                    attackers | incoming[i],
                    attacked | outgoing[i],
                )
            )

    return tuple(accepted | {arg for arg, bit in index.items() if ext & bit} for ext in maximal)


def sceptical_preferred(framework: DungAF) -> dict[str, Label]:
    """Intersect preferred IN sets and preferred OUT sets separately."""
    all_in, all_out = set(framework.arguments), set(framework.arguments)
    for extension in preferred_extensions(framework):
        all_in.intersection_update(extension)
        all_out.intersection_update(
            target for source, target in framework.attacks if source in extension
        )
    return {
        arg: Label.IN if arg in all_in else Label.OUT if arg in all_out else Label.UNDEC
        for arg in framework.arguments
    }
