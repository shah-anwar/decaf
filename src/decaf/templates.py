"""Exact Record (Active/History), CompositeGate, ChoiceHub, and HubGate evaluators."""

from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
from typing import Final

from .errors import DecafError
from .types import (
    ArgId,
    Choice,
    ChoiceHub,
    CompositeGate,
    CompositeTemplate,
    EntryKind,
    HubState,
    HubTemplate,
    Label,
    Record,
    RecordEntry,
    RecordGate,
    RecordScope,
    RecordState,
    RecordTemplate,
    RecordWorld,
)

__all__ = [
    "active_winners_2val",
    "classify_entry",
    "composite_value",
    "fixed_choice_value",
    "fixed_record_gate_value",
    "hub_state",
    "hub_value",
    "is_resolution_hub_template",
    "is_resolution_template",
    "option_value",
    "record_gate_value",
    "record_state",
]

IN, OUT, UNDEC = Label.IN, Label.OUT, Label.UNDEC

_RESOLUTION_HUB_TEMPLATES: Final = frozenset(
    (
        HubTemplate.ALL,
        HubTemplate.PRESENCE,
        HubTemplate.ABSENCE,
        HubTemplate.ABSENCE_V,
    )
)


def is_resolution_hub_template(template: HubTemplate) -> bool:
    return template in _RESOLUTION_HUB_TEMPLATES


def is_resolution_template(
    template: HubTemplate | RecordTemplate | CompositeTemplate,
) -> bool:
    if isinstance(template, HubTemplate):
        return template in _RESOLUTION_HUB_TEMPLATES
    return True


def classify_entry(gate: RecordGate, entry: RecordEntry) -> Label:
    """Apply a RecordGate's pure 3-valued classifier phi(entry)."""
    if gate.template in (RecordTemplate.PRESENCE, RecordTemplate.ABSENCE):
        return IN
    result = gate.classifier(entry)
    if not isinstance(result, Label):
        raise DecafError(f"RecordGate {gate.id!r} classifier must return Label, got {result!r}")
    return result


def active_winners_2val(
    record: Record,
    entry_in: Mapping[ArgId, bool],
    bar_in: Mapping[ArgId, bool],
) -> frozenset[ArgId]:
    """Exact 1-sentence Active winner rule under 2-valued entry and bar labels."""
    val_entries = [e for e in record.entries if e.kind is not EntryKind.MISSING]
    in_entries = [e for e in val_entries if entry_in[e.arg_id]]
    in_bars = [b for b in record.supersedes if bar_in[b.arg_id]]
    winners: set[ArgId] = set()
    for e in in_entries:
        suppressed = any(
            e.rank < b.rank < other.rank for b in in_bars for other in in_entries
        )
        if not suppressed:
            winners.add(e.arg_id)
    return frozenset(winners)


def record_state(record: Record, labels: Mapping[ArgId, Label]) -> RecordState:
    """Compute exact 3-valued Active and History states for a Record (Lemma A.3)."""
    val_entries = [e for e in record.entries if e.kind is not EntryKind.MISSING]
    missing_entries = [e for e in record.entries if e.kind is EntryKind.MISSING]

    in_entries = [e for e in val_entries if labels[e.arg_id] is IN]
    surv_entries = [e for e in val_entries if labels[e.arg_id] is not OUT]
    in_bars = [b for b in record.supersedes if labels[b.arg_id] is IN]
    surv_bars = [b for b in record.supersedes if labels[b.arg_id] is not OUT]

    active_survivors: set[ArgId] = set()
    active_clean: set[ArgId] = set()
    for e in surv_entries:
        def_sup = any(e.rank < b.rank < y.rank for b in in_bars for y in in_entries)
        if def_sup:
            continue
        active_survivors.add(e.arg_id)
        if labels[e.arg_id] is IN:
            poss_sup = any(e.rank < b.rank < y.rank for b in surv_bars for y in surv_entries)
            if not poss_sup:
                active_clean.add(e.arg_id)

    # Active is guaranteed non-empty iff at least one non-MISSING entry is IN:
    # under any completion, the highest-ranked IN entry can never be suppressed!
    active_worlds: frozenset[Choice] = (
        frozenset(active_survivors) if in_entries else frozenset(active_survivors) | {None}
    )
    open_gaps = frozenset(m.arg_id for m in missing_entries if labels[m.arg_id] is not OUT)
    definite_gaps = frozenset(m.arg_id for m in missing_entries if labels[m.arg_id] is IN)
    open_inquiries = frozenset(
        e.arg_id
        for e in record.entries
        if e.kind is EntryKind.INQUIRY
        and e.pending_lock is not None
        and labels[e.pending_lock] is UNDEC
    )
    return RecordState(
        active_survivors=frozenset(active_survivors),
        active_clean=frozenset(active_clean),
        active_worlds=active_worlds,
        history_survivors=frozenset(e.arg_id for e in surv_entries),
        history_clean=frozenset(e.arg_id for e in in_entries),
        open_gaps=open_gaps,
        definite_gaps=definite_gaps,
        open_inquiries=open_inquiries,
    )


def record_gate_value(
    gate: RecordGate,
    record: Record,
    state: RecordState,
) -> Label:
    """Evaluate a RecordGate on 3-valued RecordState (exact Lemma A.3)."""
    by_id = {e.arg_id: e for e in record.entries}
    if gate.scope is RecordScope.ACTIVE:
        surv = state.active_survivors
        non_empty = bool(state.history_clean)
        if gate.template is RecordTemplate.PRESENCE:
            return IN if non_empty else OUT if not surv else UNDEC
        if gate.template is RecordTemplate.ABSENCE:
            return OUT if non_empty else IN if not surv else UNDEC
        vals = {arg: classify_entry(gate, by_id[arg]) for arg in surv}
        if gate.template in (RecordTemplate.ALL, RecordTemplate.ANY):
            if not surv or all(vals[arg] is OUT for arg in surv):
                return OUT
            if non_empty and all(vals[arg] is IN for arg in surv):
                return IN
            return UNDEC
        assert gate.template is RecordTemplate.NONE
        if not surv or all(vals[arg] is OUT for arg in surv):
            return IN
        if non_empty and all(vals[arg] is IN for arg in surv):
            return OUT
        return UNDEC

    # HISTORY scope: ignores supersede bars; checks MISSING iff require_complete is True.
    surv = state.history_survivors
    clean = state.history_clean
    has_open_gap = gate.require_complete and bool(state.open_gaps)

    if gate.template is RecordTemplate.PRESENCE:
        if clean:
            return IN
        if not surv and not has_open_gap:
            return OUT
        return UNDEC
    if gate.template is RecordTemplate.ABSENCE:
        if clean:
            return OUT
        if not surv and not has_open_gap:
            return IN
        return UNDEC

    vals = {arg: classify_entry(gate, by_id[arg]) for arg in surv}
    if gate.template is RecordTemplate.ANY:
        if any(vals[arg] is IN for arg in clean):
            return IN
        if not has_open_gap and all(vals[arg] is OUT for arg in surv):
            return OUT
        return UNDEC
    if gate.template is RecordTemplate.NONE:
        if any(vals[arg] is IN for arg in clean):
            return OUT
        if not has_open_gap and all(vals[arg] is OUT for arg in surv):
            return IN
        return UNDEC
    assert gate.template is RecordTemplate.ALL
    if any(vals[arg] is OUT for arg in clean) or (
        not has_open_gap and all(vals[arg] is OUT for arg in surv)
    ):
        return OUT
    if not has_open_gap and clean and all(vals[arg] is IN for arg in surv):
        return IN
    return UNDEC


def fixed_record_gate_value(
    gate: RecordGate,
    record: Record,
    world: RecordWorld,
) -> Label:
    """Evaluate a RecordGate under a fixed RecordWorld during conditioning."""
    by_id = {e.arg_id: e for e in record.entries}
    if gate.scope is RecordScope.ACTIVE:
        choice = world.active_choice
        if gate.template is RecordTemplate.PRESENCE:
            return IN if choice is not None else OUT
        if gate.template is RecordTemplate.ABSENCE:
            return OUT if choice is not None else IN
        if choice is None:
            return IN if gate.template is RecordTemplate.NONE else OUT
        val = classify_entry(gate, by_id[choice])
        return val.complement() if gate.template is RecordTemplate.NONE else val

    # HISTORY scope under fixed entry_truths (non-missing IN entries + IN gaps).
    in_vals = [
        e.arg_id
        for e in record.entries
        if e.kind is not EntryKind.MISSING and world.entry_truths[e.arg_id]
    ]
    in_gaps = [
        e.arg_id
        for e in record.entries
        if e.kind is EntryKind.MISSING and world.entry_truths[e.arg_id]
    ]
    has_gap = gate.require_complete and bool(in_gaps)
    if gate.template is RecordTemplate.PRESENCE:
        if in_vals:
            return IN
        return UNDEC if has_gap else OUT
    if gate.template is RecordTemplate.ABSENCE:
        if in_vals:
            return OUT
        return UNDEC if has_gap else IN

    vals = [classify_entry(gate, by_id[arg]) for arg in in_vals]
    if gate.template is RecordTemplate.ANY:
        if any(v is IN for v in vals):
            return IN
        if not has_gap and all(v is OUT for v in vals):
            return OUT
        return UNDEC
    if gate.template is RecordTemplate.NONE:
        if any(v is IN for v in vals):
            return OUT
        if not has_gap and all(v is OUT for v in vals):
            return IN
        return UNDEC
    assert gate.template is RecordTemplate.ALL
    if any(v is OUT for v in vals) or (not has_gap and not in_vals):
        return OUT
    if not has_gap and in_vals and all(v is IN for v in vals):
        return IN
    return UNDEC


def _exact(number: int | float | Fraction) -> Fraction:
    if isinstance(number, Fraction):
        return number
    return Fraction(number) if isinstance(number, int) else Fraction(str(number))


def composite_value(gate: CompositeGate, inputs: Mapping[ArgId, Label]) -> Label:
    """Evaluate a CompositeGate over its upstream RecordGate / CompositeGate labels."""
    values = [inputs[arg] for arg in gate.inputs]
    match gate.template:
        case CompositeTemplate.ALL:
            if any(v is OUT for v in values):
                return OUT
            return IN if all(v is IN for v in values) else UNDEC
        case CompositeTemplate.ANY:
            if any(v is IN for v in values):
                return IN
            return OUT if all(v is OUT for v in values) else UNDEC
        case CompositeTemplate.NONE:
            if any(v is IN for v in values):
                return OUT
            return IN if all(v is OUT for v in values) else UNDEC
        case CompositeTemplate.AT_LEAST:
            assert gate.threshold is not None
            in_count = sum(v is IN for v in values)
            possible = sum(v is not OUT for v in values)
            if in_count >= gate.threshold:
                return IN
            return OUT if possible < gate.threshold else UNDEC
        case CompositeTemplate.WSUM:
            assert gate.threshold is not None
            threshold = _exact(gate.threshold)
            lower = sum(
                (_exact(gate.weights[arg]) for arg in gate.inputs if inputs[arg] is IN),
                Fraction(0),
            )
            upper = sum(
                (_exact(gate.weights[arg]) for arg in gate.inputs if inputs[arg] is not OUT),
                Fraction(0),
            )
            if lower >= threshold:
                return IN
            return OUT if upper < threshold else UNDEC
    raise DecafError(f"unsupported composite template {gate.template!r}")


def hub_state(hub: ChoiceHub, labels: Mapping[ArgId, Label]) -> HubState:
    """Compute exact 3-valued state for a ChoiceHub (no exhaustiveness E!)."""
    survivors = frozenset(arg for arg in hub.options if labels[arg] is not OUT)
    clean = frozenset(arg for arg in survivors if labels[arg] is IN)
    non_empty = bool(clean)
    worlds: frozenset[Choice] = survivors if non_empty else survivors | {None}
    return HubState(survivors, clean, non_empty, worlds)


def option_value(value: bool | None) -> Label:
    if value is None:
        return UNDEC
    return IN if value else OUT


def hub_value(template: HubTemplate, state: HubState, values: Mapping[ArgId, Label]) -> Label:
    survivors, clean, non_empty = state.survivors, state.clean, state.non_empty
    match template:
        case HubTemplate.ALL | HubTemplate.ABSENCE_V:
            label = UNDEC
            if not survivors or all(values[arg] is OUT for arg in survivors):
                label = OUT
            elif non_empty and all(values[arg] is IN for arg in survivors):
                label = IN
            return label if template is HubTemplate.ALL else label.complement()
        case HubTemplate.PRESENCE | HubTemplate.ABSENCE:
            label = IN if non_empty else OUT if not survivors else UNDEC
            return label if template is HubTemplate.PRESENCE else label.complement()
        case HubTemplate.SETTLED:
            if len(survivors) == len(clean) == 1:
                return IN
            return OUT if not survivors or len(clean) >= 2 else UNDEC
        case HubTemplate.CONTESTED:
            if len(clean) >= 2:
                return IN
            return OUT if len(survivors) <= 1 else UNDEC
        case HubTemplate.PRECAUTIONARY_ANY:
            if any(values[arg] is IN for arg in clean):
                return IN
            return OUT if all(values[arg] is OUT for arg in survivors) else UNDEC
    raise DecafError(f"unsupported hub template {template!r}")


def fixed_choice_value(template: HubTemplate, choice: Choice, value: Label = UNDEC) -> Label:
    match template:
        case HubTemplate.ALL:
            return OUT if choice is None else value
        case HubTemplate.PRESENCE:
            return OUT if choice is None else IN
        case HubTemplate.ABSENCE:
            return IN if choice is None else OUT
        case HubTemplate.ABSENCE_V:
            return IN if choice is None else value.complement()
    raise DecafError(f"non-resolution hub template {template!r} cannot be fixed-choice evaluated")
