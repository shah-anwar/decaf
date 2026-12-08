"""Independent brute-force joint-resolution oracle for DeCAF v0.7.0."""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from fractions import Fraction
from graphlib import TopologicalSorter
from itertools import product
from types import MappingProxyType

from .errors import DecafError
from .templates import active_winners_2val, classify_entry, is_resolution_hub_template
from .types import (
    Choice,
    CompositeGate,
    CompositeTemplate,
    DeCAF,
    EntryKind,
    HubGate,
    HubTemplate,
    Label,
    Record,
    RecordGate,
    RecordScope,
    RecordTemplate,
)
from .validation import validate

__all__ = ["OracleResult", "Resolution", "enumerate_resolutions", "evaluate_oracle"]

_Vertex = tuple[str, str]
_Pair = tuple[str, str]


@dataclass(frozen=True, slots=True)
class Resolution:
    orientations: tuple[_Pair, ...]
    completions: Mapping[_Pair, bool]
    choices: Mapping[str, Choice]
    active_choices: Mapping[str, Choice]
    labels: Mapping[str, Label]

    def __post_init__(self) -> None:
        object.__setattr__(self, "orientations", tuple(self.orientations))
        for attr in ("completions", "choices", "active_choices", "labels"):
            object.__setattr__(self, attr, MappingProxyType(dict(getattr(self, attr))))


@dataclass(frozen=True, slots=True)
class OracleResult:
    labels: Mapping[str, Label]
    selection_labels: Mapping[str, Label]
    resolution_count: int

    def __post_init__(self) -> None:
        object.__setattr__(self, "labels", MappingProxyType(dict(self.labels)))
        object.__setattr__(
            self, "selection_labels", MappingProxyType(dict(self.selection_labels))
        )


def _exact(number: int | float | Fraction) -> Fraction:
    if isinstance(number, Fraction):
        return number
    return Fraction(number) if isinstance(number, int) else Fraction(str(number))


def _record_gate_truth(
    gate: RecordGate,
    record: Record,
    accepted: Mapping[str, bool],
    active_choice: Choice,
    completions: Mapping[_Pair, bool],
) -> bool:
    by_id = {e.arg_id: e for e in record.entries}

    def phi_bool(entry_id: str) -> bool:
        entry = by_id[entry_id]
        if entry.kind is EntryKind.MISSING:
            return completions[(gate.id, entry_id)]
        res = classify_entry(gate, entry)
        if res is Label.IN:
            return True
        if res is Label.OUT:
            return False
        return completions[(gate.id, entry_id)]

    if gate.scope is RecordScope.ACTIVE:
        if gate.template is RecordTemplate.PRESENCE:
            return active_choice is not None
        if gate.template is RecordTemplate.ABSENCE:
            return active_choice is None
        if active_choice is None:
            return gate.template is RecordTemplate.NONE
        val = phi_bool(active_choice)
        return (not val) if gate.template is RecordTemplate.NONE else val

    # HISTORY scope
    in_vals = [
        e.arg_id
        for e in record.entries
        if e.kind is not EntryKind.MISSING and accepted[e.arg_id]
    ]
    in_gaps = [
        e.arg_id
        for e in record.entries
        if gate.require_complete and e.kind is EntryKind.MISSING and accepted[e.arg_id]
    ]
    if gate.template is RecordTemplate.PRESENCE:
        return bool(in_vals) or any(phi_bool(m) for m in in_gaps)
    if gate.template is RecordTemplate.ABSENCE:
        return not (bool(in_vals) or any(phi_bool(m) for m in in_gaps))
    all_items = [*in_vals, *in_gaps]
    if gate.template is RecordTemplate.ANY:
        return any(phi_bool(x) for x in all_items)
    if gate.template is RecordTemplate.NONE:
        return not any(phi_bool(x) for x in all_items)
    assert gate.template is RecordTemplate.ALL
    return bool(all_items) and all(phi_bool(x) for x in all_items)


def _composite_truth(gate: CompositeGate, accepted: Mapping[str, bool]) -> bool:
    match gate.template:
        case CompositeTemplate.ALL:
            return all(accepted[inp] for inp in gate.inputs)
        case CompositeTemplate.ANY:
            return any(accepted[inp] for inp in gate.inputs)
        case CompositeTemplate.NONE:
            return not any(accepted[inp] for inp in gate.inputs)
        case CompositeTemplate.AT_LEAST:
            assert gate.threshold is not None
            return sum(accepted[inp] for inp in gate.inputs) >= gate.threshold
        case CompositeTemplate.WSUM:
            assert gate.threshold is not None
            total = sum(
                (_exact(gate.weights[inp]) for inp in gate.inputs if accepted[inp]),
                Fraction(0),
            )
            return total >= _exact(gate.threshold)
    raise DecafError(f"unsupported composite template {gate.template!r}")


def _hub_gate_truth(
    gate: HubGate,
    choice: Choice,
    completions: Mapping[_Pair, bool],
) -> bool:
    if gate.template is HubTemplate.PRESENCE:
        return choice is not None
    if gate.template is HubTemplate.ABSENCE:
        return choice is None
    if choice is None:
        return gate.template is HubTemplate.ABSENCE_V
    val = gate.beta[choice] if choice in gate.beta else completions[(gate.id, choice)]
    return (not val) if gate.template is HubTemplate.ABSENCE_V else val


def _completions(
    framework: DeCAF,
    orientation: tuple[_Pair, ...],
    incoming: Mapping[str, list[str]],
    dependencies: Mapping[_Vertex, list[_Vertex]],
    missing: tuple[_Pair, ...],
) -> Iterator[Resolution]:
    schedule = tuple(TopologicalSorter(dependencies).static_order())
    records = {r.id: r for r in framework.records}
    record_gates = {g.id: g for g in framework.record_gates}
    composites = {g.id: g for g in framework.composites}
    choice_hubs = {h.id: h for h in framework.choice_hubs}
    hub_gates = {g.id: g for g in framework.hub_gates}
    reliances: dict[str, list[str]] = {arg: [] for arg in framework.arguments}
    for link in framework.reliances:
        reliances[link.target].append(link.source)

    for bits in product((False, True), repeat=len(missing)):
        completions = dict(zip(missing, bits, strict=True))
        stack: list[
            tuple[int, dict[str, bool], dict[str, Choice], dict[str, Choice]]
        ] = [(0, {}, {}, {})]
        while stack:
            start, accepted, choices, active_choices = stack.pop()
            for index in range(start, len(schedule)):
                kind, name = schedule[index]
                if kind == "arg":
                    gate_ok = True
                    if name in record_gates:
                        rg = record_gates[name]
                        gate_ok = _record_gate_truth(
                            rg,
                            records[rg.record_id],
                            accepted,
                            active_choices[rg.record_id],
                            completions,
                        )
                    elif name in composites:
                        gate_ok = _composite_truth(composites[name], accepted)
                    elif name in hub_gates:
                        hg = hub_gates[name]
                        gate_ok = _hub_gate_truth(hg, choices[hg.source_hub], completions)
                    accepted[name] = (
                        not any(accepted[att] for att in incoming[name])
                        and all(accepted[src] for src in reliances[name])
                        and gate_ok
                    )
                    continue

                if kind == "hub":
                    hub = choice_hubs[name]
                    opts: list[Choice] = [opt for opt in hub.options if accepted[opt]]
                    if not opts:
                        opts = [None]
                    for ch in reversed(opts[1:]):
                        stack.append(
                            (
                                index + 1,
                                accepted.copy(),
                                {**choices, name: ch},
                                active_choices.copy(),
                            )
                        )
                    choices[name] = opts[0]
                    continue

                assert kind == "record"
                rec = records[name]
                winners = active_winners_2val(rec, accepted, accepted)
                acts: list[Choice] = list(sorted(winners)) if winners else [None]
                for ch in reversed(acts[1:]):
                    stack.append(
                        (
                            index + 1,
                            accepted.copy(),
                            choices.copy(),
                            {**active_choices, name: ch},
                        )
                    )
                active_choices[name] = acts[0]

            yield Resolution(
                orientation,
                completions,
                choices,
                active_choices,
                {arg: Label.IN if truth else Label.OUT for arg, truth in accepted.items()},
            )


def enumerate_resolutions(
    framework: DeCAF, *, max_resolutions: int = 200_000
) -> Iterator[Resolution]:
    """Enumerate all strict orientations, unknown classifier/beta/gap completions, and choices."""
    validate(framework)
    if type(max_resolutions) is not int or max_resolutions < 1:
        raise DecafError("max_resolutions must be a positive integer")
    if any(not is_resolution_hub_template(hg.template) for hg in framework.hub_gates):
        raise DecafError("joint resolutions require resolution hub templates")

    records = {r.id: r for r in framework.records}
    choice_hubs = {h.id: h for h in framework.choice_hubs}
    prerequisites: dict[_Vertex, list[_Vertex]] = {
        ("arg", arg): [] for arg in sorted(framework.arguments)
    }
    for rec in framework.records:
        prerequisites[("record", rec.id)] = [
            ("arg", e.arg_id) for e in rec.entries
        ] + [("arg", b.arg_id) for b in rec.supersedes]
    for hub in framework.choice_hubs:
        prerequisites[("hub", hub.id)] = [("arg", opt) for opt in hub.options]
    for link in framework.reliances:
        prerequisites[("arg", link.target)].append(("arg", link.source))

    missing: list[_Pair] = []
    for rg in framework.record_gates:
        prerequisites[("arg", rg.id)].append(("record", rg.record_id))
        rec = records[rg.record_id]
        for entry in rec.entries:
            if entry.kind is EntryKind.MISSING:
                if rg.scope is RecordScope.HISTORY and rg.require_complete:
                    missing.append((rg.id, entry.arg_id))
            elif classify_entry(rg, entry) is Label.UNDEC:
                missing.append((rg.id, entry.arg_id))
    for cg in framework.composites:
        for inp in cg.inputs:
            prerequisites[("arg", cg.id)].append(("arg", inp))
    for hg in framework.hub_gates:
        prerequisites[("arg", hg.id)].append(("hub", hg.source_hub))
        for opt in choice_hubs[hg.source_hub].options:
            if opt not in hg.beta and hg.template in (HubTemplate.ALL, HubTemplate.ABSENCE_V):
                missing.append((hg.id, opt))

    strict = [(edge.source, edge.target) for edge in framework.attacks if not edge.mutual]
    mutual = [
        (edge.source, edge.target)
        for edge in framework.attacks
        if edge.mutual and edge.source < edge.target
    ]
    count = 0
    for bits in product((False, True), repeat=len(mutual)):
        orientation = tuple(
            (b, a) if flip else (a, b) for (a, b), flip in zip(mutual, bits, strict=True)
        )
        incoming: dict[str, list[str]] = {arg: [] for arg in framework.arguments}
        dependencies = {vertex: before.copy() for vertex, before in prerequisites.items()}
        for source, target in (*strict, *orientation):
            incoming[target].append(source)
            dependencies[("arg", target)].append(("arg", source))
        for resolution in _completions(
            framework, orientation, incoming, dependencies, tuple(missing)
        ):
            count += 1
            if count > max_resolutions:
                raise DecafError(f"joint resolutions exceed the cap ({max_resolutions})")
            yield resolution


def evaluate_oracle(framework: DeCAF, *, max_resolutions: int = 200_000) -> OracleResult:
    """Intersect all 2-valued argument labels and selection labels across resolutions."""
    hub_option_owner = {
        opt: hub.id for hub in framework.choice_hubs for opt in hub.options
    }
    rec_entry_owner = {
        e.arg_id: rec.id
        for rec in framework.records
        for e in rec.entries
        if e.kind is not EntryKind.MISSING
    }
    consensus: dict[str, Label] = {}
    sel_consensus: dict[str, Label] = {}
    count = 0
    for res in enumerate_resolutions(framework, max_resolutions=max_resolutions):
        sel_run: dict[str, Label] = {}
        for arg, label in res.labels.items():
            if arg in hub_option_owner:
                sel_run[arg] = (
                    Label.IN if res.choices[hub_option_owner[arg]] == arg else Label.OUT
                )
            elif arg in rec_entry_owner:
                sel_run[arg] = (
                    Label.IN if res.active_choices[rec_entry_owner[arg]] == arg else Label.OUT
                )
            else:
                sel_run[arg] = label
        if count == 0:
            consensus.update(res.labels)
            sel_consensus.update(sel_run)
        else:
            for arg, label in res.labels.items():
                if consensus[arg] is not label:
                    consensus[arg] = Label.UNDEC
                if sel_consensus[arg] is not sel_run[arg]:
                    sel_consensus[arg] = Label.UNDEC
        count += 1
    return OracleResult(consensus, sel_consensus, count)
