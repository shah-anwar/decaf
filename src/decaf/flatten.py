"""Unconditional pure-Dung flattening (4-cycle Supersede Bars + cliques) & Dung solvers."""

from __future__ import annotations

from collections import deque
from collections.abc import Hashable, Iterable, Mapping
from dataclasses import dataclass
from typing import TypeVar

from .errors import DecafError
from .templates import classify_entry, is_resolution_hub_template
from .types import (
    ArgId,
    CompositeTemplate,
    DeCAF,
    EntryKind,
    HubTemplate,
    Label,
    RecordScope,
    RecordTemplate,
)
from .validation import validate

__all__ = [
    "DungAF",
    "FlattenedAF",
    "flatten",
    "flatten_with_selectors",
    "grounded",
    "preferred_extensions",
    "sceptical_preferred",
]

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


@dataclass(frozen=True, slots=True)
class FlattenedAF:
    dung: DungAF
    option_selectors: Mapping[ArgId, str]
    active_selectors: Mapping[ArgId, str]


def flatten_with_selectors(framework: DeCAF) -> FlattenedAF:
    """Unconditionally flatten Layer 1 DeCAF (Boolean/resolution fragment) into pure Dung.

    Uses 4-node even cycles for Supersede Bars (zero odd cycles) and selection projections
    `x -> ¬x -> sel(x)` / `act(x)` so upstream reply trees are never polluted by downstream
    cliques or supersession attacks.
    """
    graph = validate(framework)
    for cg in framework.composites:
        if cg.template not in (
            CompositeTemplate.ALL,
            CompositeTemplate.ANY,
            CompositeTemplate.NONE,
        ):
            raise DecafError(
                f"pure-Dung flattening requires Boolean composites, got {cg.template!r}"
            )
    for hg in framework.hub_gates:
        if not is_resolution_hub_template(hg.template):
            raise DecafError(
                f"pure-Dung flattening requires resolution hub gates, got {hg.template!r}"
            )

    arguments = set(framework.arguments)
    attacks = {(edge.source, edge.target) for edge in framework.attacks}

    def fresh(base: str) -> str:
        name = base
        while name in arguments:
            name += "#"
        arguments.add(name)
        return name

    neg_cache: dict[str, str] = {}

    def neg(node: str) -> str:
        if node not in neg_cache:
            helper = fresh(f"¬{node}")
            attacks.add((node, helper))
            neg_cache[node] = helper
        return neg_cache[node]

    def and2(a: str, b: str, label: str) -> str:
        node = fresh(label)
        attacks.add((neg(a), node))
        attacks.add((neg(b), node))
        return node

    # 1. ChoiceHub selection projections and mutual-attack cliques.
    option_selectors: dict[ArgId, str] = {}
    for hub in framework.choice_hubs:
        sels = []
        for opt in hub.options:
            sel = fresh(f"sel({opt})")
            attacks.add((neg(opt), sel))
            option_selectors[opt] = sel
            sels.append(sel)
        for i, a in enumerate(sels):
            for b in sels[i + 1 :]:
                attacks.add((a, b))
                attacks.add((b, a))

    # 2. Record Active selection projections and 4-node even-cycle Supersede Bar gadgets.
    active_selectors: dict[ArgId, str] = {}
    for rec in framework.records:
        if rec.id not in graph.record_has_active_gates:
            continue
        val_entries = [e for e in rec.entries if e.kind is not EntryKind.MISSING]
        for e in val_entries:
            act = fresh(f"act({e.arg_id})")
            attacks.add((neg(e.arg_id), act))
            active_selectors[e.arg_id] = act
        for i, e1 in enumerate(val_entries):
            for e2 in val_entries[i + 1 :]:
                a1, a2 = active_selectors[e1.arg_id], active_selectors[e2.arg_id]
                if e1.rank == e2.rank:
                    attacks.add((a1, a2))
                    attacks.add((a2, a1))
                    continue
                lo, hi = (e1, e2) if e1.rank < e2.rank else (e2, e1)
                a_lo, a_hi = active_selectors[lo.arg_id], active_selectors[hi.arg_id]
                bars = [b for b in rec.supersedes if lo.rank < b.rank < hi.rank]
                if not bars:
                    attacks.add((a_lo, a_hi))
                    attacks.add((a_hi, a_lo))
                else:
                    # 4-cycle gadget: a_lo -> ¬a_lo -> att(lo, hi) -> a_hi -> a_lo
                    # with each separating supersede bar b -> att(lo, hi).
                    attacks.add((a_hi, a_lo))
                    att = fresh(f"att({lo.arg_id},{hi.arg_id})")
                    attacks.add((neg(a_lo), att))
                    attacks.add((att, a_hi))
                    for bar in bars:
                        attacks.add((bar.arg_id, att))

    # 3. RecordGate gadgets (Active and History scopes).
    for rg in framework.record_gates:
        rec = graph.records[rg.record_id]
        val_entries = [e for e in rec.entries if e.kind is not EntryKind.MISSING]
        missing_entries = [e for e in rec.entries if e.kind is EntryKind.MISSING]

        if rg.scope is RecordScope.ACTIVE:
            if rg.template is RecordTemplate.PRESENCE:
                none_act = fresh(f"none({rg.id})")
                for e in val_entries:
                    attacks.add((active_selectors[e.arg_id], none_act))
                attacks.add((none_act, rg.id))
            elif rg.template is RecordTemplate.ABSENCE:
                for e in val_entries:
                    attacks.add((active_selectors[e.arg_id], rg.id))
            else:
                goods: list[str] = []
                for e in val_entries:
                    phi = classify_entry(rg, e)
                    act = active_selectors[e.arg_id]
                    if phi is Label.IN:
                        goods.append(act)
                    elif phi is Label.UNDEC:
                        u = fresh(f"u({rg.id},{e.arg_id})")
                        u_bar = fresh(f"ū({rg.id},{e.arg_id})")
                        attacks.add((u, u_bar))
                        attacks.add((u_bar, u))
                        goods.append(and2(act, u, f"good({rg.id},{e.arg_id})"))
                if rg.template in (RecordTemplate.ALL, RecordTemplate.ANY):
                    none_good = fresh(f"none({rg.id})")
                    for g in goods:
                        attacks.add((g, none_good))
                    attacks.add((none_good, rg.id))
                else:
                    assert rg.template is RecordTemplate.NONE
                    for g in goods:
                        attacks.add((g, rg.id))
        else:
            # HISTORY scope: ignores supersede bars; handles MISSING iff require_complete.
            gap_pos: list[str] = []
            gap_neg: list[str] = []
            if rg.require_complete:
                for m in missing_entries:
                    u = fresh(f"u({rg.id},{m.arg_id})")
                    u_bar = fresh(f"ū({rg.id},{m.arg_id})")
                    attacks.add((u, u_bar))
                    attacks.add((u_bar, u))
                    gap_pos.append(and2(m.arg_id, u, f"gpos({rg.id},{m.arg_id})"))
                    gap_neg.append(and2(m.arg_id, u_bar, f"gneg({rg.id},{m.arg_id})"))

            if rg.template is RecordTemplate.PRESENCE:
                none_pres = fresh(f"none({rg.id})")
                for e in val_entries:
                    attacks.add((e.arg_id, none_pres))
                for gp in gap_pos:
                    attacks.add((gp, none_pres))
                attacks.add((none_pres, rg.id))
            elif rg.template is RecordTemplate.ABSENCE:
                for e in val_entries:
                    attacks.add((e.arg_id, rg.id))
                for gp in gap_pos:
                    attacks.add((gp, rg.id))
            elif rg.template in (RecordTemplate.ANY, RecordTemplate.NONE):
                goods = list(gap_pos)
                for e in val_entries:
                    phi = classify_entry(rg, e)
                    if phi is Label.IN:
                        goods.append(e.arg_id)
                    elif phi is Label.UNDEC:
                        u = fresh(f"u({rg.id},{e.arg_id})")
                        u_bar = fresh(f"ū({rg.id},{e.arg_id})")
                        attacks.add((u, u_bar))
                        attacks.add((u_bar, u))
                        goods.append(and2(e.arg_id, u, f"good({rg.id},{e.arg_id})"))
                if rg.template is RecordTemplate.ANY:
                    none_good = fresh(f"none({rg.id})")
                    for g in goods:
                        attacks.add((g, none_good))
                    attacks.add((none_good, rg.id))
                else:
                    for g in goods:
                        attacks.add((g, rg.id))
            else:
                assert rg.template is RecordTemplate.ALL
                none_pres = fresh(f"none({rg.id})")
                for e in val_entries:
                    attacks.add((e.arg_id, none_pres))
                    phi = classify_entry(rg, e)
                    if phi is Label.OUT:
                        attacks.add((e.arg_id, rg.id))
                    elif phi is Label.UNDEC:
                        u = fresh(f"u({rg.id},{e.arg_id})")
                        u_bar = fresh(f"ū({rg.id},{e.arg_id})")
                        attacks.add((u, u_bar))
                        attacks.add((u_bar, u))
                        attacks.add((and2(e.arg_id, u_bar, f"bad({rg.id},{e.arg_id})"), rg.id))
                for gp in gap_pos:
                    attacks.add((gp, none_pres))
                for gn in gap_neg:
                    attacks.add((gn, rg.id))
                attacks.add((none_pres, rg.id))

    # 4. Boolean CompositeGate gadgets.
    for cg in framework.composites:
        if cg.template is CompositeTemplate.ALL:
            for inp in cg.inputs:
                attacks.add((neg(inp), cg.id))
        elif cg.template is CompositeTemplate.ANY:
            none_inp = fresh(f"none({cg.id})")
            for inp in cg.inputs:
                attacks.add((inp, none_inp))
            attacks.add((none_inp, cg.id))
        else:
            assert cg.template is CompositeTemplate.NONE
            for inp in cg.inputs:
                attacks.add((inp, cg.id))

    # 5. Resolution HubGate gadgets (strictly beta: option_id -> bool).
    for hg in framework.hub_gates:
        hub = graph.choice_hubs[hg.source_hub]
        if hg.template is HubTemplate.PRESENCE:
            none_sel = fresh(f"none({hg.id})")
            for opt in hub.options:
                attacks.add((option_selectors[opt], none_sel))
            attacks.add((none_sel, hg.id))
        elif hg.template is HubTemplate.ABSENCE:
            for opt in hub.options:
                attacks.add((option_selectors[opt], hg.id))
        else:
            goods = []
            for opt in hub.options:
                sel = option_selectors[opt]
                if opt not in hg.beta:
                    u = fresh(f"u({hg.id},{opt})")
                    u_bar = fresh(f"ū({hg.id},{opt})")
                    attacks.add((u, u_bar))
                    attacks.add((u_bar, u))
                    goods.append(and2(sel, u, f"good({hg.id},{opt})"))
                elif hg.beta[opt]:
                    goods.append(sel)
            if hg.template is HubTemplate.ALL:
                none_good = fresh(f"none({hg.id})")
                for g in goods:
                    attacks.add((g, none_good))
                attacks.add((none_good, hg.id))
            else:
                assert hg.template is HubTemplate.ABSENCE_V
                for g in goods:
                    attacks.add((g, hg.id))

    # 6. All reliances (RecordGate, CompositeGate, HubGate) flatten via double negation.
    for rel in framework.reliances:
        attacks.add((neg(rel.source), rel.target))

    return FlattenedAF(
        DungAF(frozenset(arguments), frozenset(attacks)),
        option_selectors,
        active_selectors,
    )


def flatten(framework: DeCAF) -> DungAF:
    """Return the unconditional pure-Dung AF for a Layer 1 DeCAF."""
    return flatten_with_selectors(framework).dung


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

    maximal: list[int] = []
    stack = [((1 << len(nodes)) - 1, 0, 0, 0)]
    while stack:
        remaining, chosen, attackers, attacked = stack.pop()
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
