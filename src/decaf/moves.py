"""Append-only DeCAF v0.7.0 graph moves, MoveEvent log, and deterministic prefix replay."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field
from fractions import Fraction
from types import MappingProxyType

from .errors import MoveError, WellFormednessError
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
    Label,
    Record,
    RecordEntry,
    RecordGate,
    RecordId,
    RecordScope,
    RecordTemplate,
    Reliance,
    SupersedeBar,
)
from .validation import validate

__all__ = [
    "MoveEvent",
    "add_choice_option",
    "add_composite",
    "add_entry",
    "add_hub_gate",
    "add_missing_gap",
    "add_record",
    "add_record_gate",
    "add_reply",
    "add_supersede",
    "annotate_gate",
    "apply_move",
    "confirm_inquiry",
    "open_inquiry",
    "refute_inquiry",
    "replay",
]


def _admit(candidate: DeCAF) -> DeCAF:
    try:
        validate(candidate)
    except WellFormednessError as exc:
        raise MoveError(str(exc)) from exc
    return candidate


def _ensure_fresh(framework: DeCAF, *ids: str) -> None:
    taken = (
        framework.arguments
        | {r.id for r in framework.records}
        | {h.id for h in framework.choice_hubs}
    )
    seen: set[str] = set()
    for item in ids:
        if item in taken or item in seen:
            raise MoveError(f"identifier {item!r} already exists in framework")
        seen.add(item)


def _to_rank(rank: int | float | Fraction) -> Fraction:
    if isinstance(rank, Fraction):
        return rank
    if type(rank) is int:
        return Fraction(rank)
    if type(rank) is float:
        return Fraction(str(rank))
    raise MoveError(f"invalid rank {rank!r}")


def _next_rank(record: Record) -> Fraction:
    ranks = [e.rank for e in record.entries] + [b.rank for b in record.supersedes]
    return (max(ranks) + Fraction(100)) if ranks else Fraction(100)


def _replace_record(framework: DeCAF, updated: Record) -> tuple[Record, ...]:
    return tuple(updated if rec.id == updated.id else rec for rec in framework.records)


def add_record(
    framework: DeCAF,
    record_id: RecordId,
    *,
    variable: str | None = None,
    subject: str | None = None,
) -> DeCAF:
    """Create a new empty Record on the Records side (valid even while unreferenced)."""
    _ensure_fresh(framework, record_id)
    new_rec = Record(record_id, (), (), variable=variable, subject=subject)
    return _admit(
        DeCAF(
            arguments=framework.arguments,
            attacks=framework.attacks,
            records=(*framework.records, new_rec),
            record_gates=framework.record_gates,
            composites=framework.composites,
            choice_hubs=framework.choice_hubs,
            hub_gates=framework.hub_gates,
            reliances=framework.reliances,
            argument_types=framework.argument_types,
            template_refs=framework.template_refs,
        )
    )


def add_entry(
    framework: DeCAF,
    record_id: RecordId,
    entry_id: ArgId,
    *,
    value: object = None,
    rank: int | float | Fraction | None = None,
    metadata: object = None,
    reliances: Iterable[ArgId] = (),
) -> DeCAF:
    """Append a typed Entry to an existing Record at the given immutable rank."""
    rec = next((r for r in framework.records if r.id == record_id), None)
    if rec is None:
        raise MoveError(f"unknown record {record_id!r}")
    _ensure_fresh(framework, entry_id)
    if rank is None:
        # Default to same rank as latest non-empty entry section, or 100 if empty.
        entry_ranks = [e.rank for e in rec.entries]
        chosen_rank = max(entry_ranks) if entry_ranks else Fraction(100)
    else:
        chosen_rank = _to_rank(rank)
    new_entry = RecordEntry(
        arg_id=entry_id,
        kind=EntryKind.ENTRY,
        rank=chosen_rank,
        value=value,
        metadata=metadata,
    )
    updated = Record(
        rec.id,
        (*rec.entries, new_entry),
        rec.supersedes,
        variable=rec.variable,
        subject=rec.subject,
    )
    new_rels = tuple(Reliance(src, entry_id) for src in reliances)
    return _admit(
        DeCAF(
            arguments=framework.arguments | {entry_id},
            attacks=framework.attacks,
            records=_replace_record(framework, updated),
            record_gates=framework.record_gates,
            composites=framework.composites,
            choice_hubs=framework.choice_hubs,
            hub_gates=framework.hub_gates,
            reliances=(*framework.reliances, *new_rels),
            argument_types=framework.argument_types,
            template_refs=framework.template_refs,
        )
    )


def add_missing_gap(
    framework: DeCAF,
    record_id: RecordId,
    gap_id: ArgId,
    *,
    rank: int | float | Fraction | None = None,
    metadata: object = None,
) -> DeCAF:
    """Append a wildcard MISSING gap marker to an existing Record."""
    rec = next((r for r in framework.records if r.id == record_id), None)
    if rec is None:
        raise MoveError(f"unknown record {record_id!r}")
    _ensure_fresh(framework, gap_id)
    chosen_rank = _next_rank(rec) if rank is None else _to_rank(rank)
    gap = RecordEntry(
        arg_id=gap_id,
        kind=EntryKind.MISSING,
        rank=chosen_rank,
        metadata=metadata,
    )
    updated = Record(
        rec.id,
        (*rec.entries, gap),
        rec.supersedes,
        variable=rec.variable,
        subject=rec.subject,
    )
    return _admit(
        DeCAF(
            arguments=framework.arguments | {gap_id},
            attacks=framework.attacks,
            records=_replace_record(framework, updated),
            record_gates=framework.record_gates,
            composites=framework.composites,
            choice_hubs=framework.choice_hubs,
            hub_gates=framework.hub_gates,
            reliances=framework.reliances,
            argument_types=framework.argument_types,
            template_refs=framework.template_refs,
        )
    )


def add_supersede(
    framework: DeCAF,
    record_id: RecordId,
    bar_id: ArgId,
    entry_id: ArgId,
    *,
    value: object = None,
    bar_rank: int | float | Fraction | None = None,
    entry_rank: int | float | Fraction | None = None,
    scheme: str = "supersede",
    metadata: object = None,
) -> DeCAF:
    """Append an attackable SupersedeBar and Entry at immutable ranks.

    Supports both normal newer supersession (existing < bar_rank < entry_rank)
    and append-only in-place historical backfill (entry_rank < bar_rank < existing).
    """
    rec = next((r for r in framework.records if r.id == record_id), None)
    if rec is None:
        raise MoveError(f"unknown record {record_id!r}")
    _ensure_fresh(framework, bar_id, entry_id)
    if bar_rank is None and entry_rank is None:
        base = _next_rank(rec)
        chosen_bar_rank = base - Fraction(50)
        chosen_entry_rank = base
    elif bar_rank is not None and entry_rank is not None:
        chosen_bar_rank = _to_rank(bar_rank)
        chosen_entry_rank = _to_rank(entry_rank)
    else:
        raise MoveError("provide both bar_rank and entry_rank, or omit both")

    new_bar = SupersedeBar(arg_id=bar_id, rank=chosen_bar_rank, scheme=scheme)
    new_entry = RecordEntry(
        arg_id=entry_id,
        kind=EntryKind.ENTRY,
        rank=chosen_entry_rank,
        value=value,
        metadata=metadata,
    )
    updated = Record(
        rec.id,
        (*rec.entries, new_entry),
        (*rec.supersedes, new_bar),
        variable=rec.variable,
        subject=rec.subject,
    )
    return _admit(
        DeCAF(
            arguments=framework.arguments | {bar_id, entry_id},
            attacks=framework.attacks,
            records=_replace_record(framework, updated),
            record_gates=framework.record_gates,
            composites=framework.composites,
            choice_hubs=framework.choice_hubs,
            hub_gates=framework.hub_gates,
            reliances=framework.reliances,
            argument_types=framework.argument_types,
            template_refs=framework.template_refs,
        )
    )


def open_inquiry(
    framework: DeCAF,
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
) -> DeCAF:
    """Open an Inquiry (`q <---> pending(q)`) on a Record (optionally as a Superseding Inquiry)."""
    rec = next((r for r in framework.records if r.id == record_id), None)
    if rec is None:
        raise MoveError(f"unknown record {record_id!r}")
    lock_id = pending_lock_id or f"pending({inquiry_id})"
    fresh_ids = [inquiry_id, lock_id]
    if supersede_bar_id is not None:
        fresh_ids.append(supersede_bar_id)
    _ensure_fresh(framework, *fresh_ids)

    new_bars = list(rec.supersedes)
    extra_attacks: list[AttackEdge] = [
        AttackEdge(inquiry_id, lock_id, mutual=True),
        AttackEdge(lock_id, inquiry_id, mutual=True),
    ]
    if supersede_bar_id is not None:
        if bar_rank is None and rank is None:
            base = _next_rank(rec)
            chosen_bar_rank = base - Fraction(50)
            chosen_rank = base
        elif bar_rank is not None and rank is not None:
            chosen_bar_rank = _to_rank(bar_rank)
            chosen_rank = _to_rank(rank)
        else:
            raise MoveError("Superseding Inquiry requires both bar_rank and rank, or neither")
        new_bars.append(SupersedeBar(supersede_bar_id, chosen_bar_rank, scheme=bar_scheme))
        # By dormant-and-revive, while inquiry_id is UNDEC the bar pauses older entries
        # to UNDEC; if inquiry_id is refuted (OUT) the bar goes dormant automatically;
        # if inquiry_id is confirmed (IN) the bar supersedes older entries!
    else:
        if rank is None:
            entry_ranks = [e.rank for e in rec.entries]
            chosen_rank = max(entry_ranks) if entry_ranks else Fraction(100)
        else:
            chosen_rank = _to_rank(rank)

    entry = RecordEntry(
        arg_id=inquiry_id,
        kind=EntryKind.INQUIRY,
        rank=chosen_rank,
        pending_lock=lock_id,
        value=value,
        metadata=metadata,
    )
    updated = Record(
        rec.id,
        (*rec.entries, entry),
        tuple(new_bars),
        variable=rec.variable,
        subject=rec.subject,
    )
    return _admit(
        DeCAF(
            arguments=framework.arguments | set(fresh_ids),
            attacks=(*framework.attacks, *extra_attacks),
            records=_replace_record(framework, updated),
            record_gates=framework.record_gates,
            composites=framework.composites,
            choice_hubs=framework.choice_hubs,
            hub_gates=framework.hub_gates,
            reliances=framework.reliances,
            argument_types=framework.argument_types,
            template_refs=framework.template_refs,
        )
    )


def confirm_inquiry(
    framework: DeCAF,
    record_id: RecordId,
    inquiry_id: ArgId,
    confirm_id: ArgId,
    *,
    value: object = None,
    metadata: object = None,
) -> DeCAF:
    """Confirm an open Inquiry by attacking its pending_lock (promoting q -> IN).

    If `value` or `metadata` is supplied (filling a blank Inquiry payload), records the
    confirmed payload on the promoted Entry without modifying any graph edges.
    """
    rec = next((r for r in framework.records if r.id == record_id), None)
    if rec is None:
        raise MoveError(f"unknown record {record_id!r}")
    entry = next((e for e in rec.entries if e.arg_id == inquiry_id), None)
    if entry is None or entry.kind is not EntryKind.INQUIRY or entry.pending_lock is None:
        raise MoveError(f"{inquiry_id!r} is not an inquiry on record {record_id!r}")
    _ensure_fresh(framework, confirm_id)
    updated_entries = tuple(
        RecordEntry(
            arg_id=e.arg_id,
            kind=e.kind,
            rank=e.rank,
            pending_lock=e.pending_lock,
            value=e.value if value is None else value,
            metadata=e.metadata if metadata is None else metadata,
        )
        if e.arg_id == inquiry_id
        else e
        for e in rec.entries
    )
    updated_rec = Record(
        rec.id,
        updated_entries,
        rec.supersedes,
        variable=rec.variable,
        subject=rec.subject,
    )
    return _admit(
        DeCAF(
            arguments=framework.arguments | {confirm_id},
            attacks=(*framework.attacks, AttackEdge(confirm_id, entry.pending_lock)),
            records=_replace_record(framework, updated_rec),
            record_gates=framework.record_gates,
            composites=framework.composites,
            choice_hubs=framework.choice_hubs,
            hub_gates=framework.hub_gates,
            reliances=framework.reliances,
            argument_types=framework.argument_types,
            template_refs=framework.template_refs,
        )
    )


def refute_inquiry(
    framework: DeCAF,
    record_id: RecordId,
    inquiry_id: ArgId,
    refute_id: ArgId,
) -> DeCAF:
    """Refute/decline an open Inquiry by attacking q (turning q -> OUT; reopenable)."""
    rec = next((r for r in framework.records if r.id == record_id), None)
    if rec is None:
        raise MoveError(f"unknown record {record_id!r}")
    entry = next((e for e in rec.entries if e.arg_id == inquiry_id), None)
    if entry is None or entry.kind is not EntryKind.INQUIRY:
        raise MoveError(f"{inquiry_id!r} is not an inquiry on record {record_id!r}")
    _ensure_fresh(framework, refute_id)
    return _admit(
        DeCAF(
            arguments=framework.arguments | {refute_id},
            attacks=(*framework.attacks, AttackEdge(refute_id, inquiry_id)),
            records=framework.records,
            record_gates=framework.record_gates,
            composites=framework.composites,
            choice_hubs=framework.choice_hubs,
            hub_gates=framework.hub_gates,
            reliances=framework.reliances,
            argument_types=framework.argument_types,
            template_refs=framework.template_refs,
        )
    )


def add_record_gate(
    framework: DeCAF,
    gate: RecordGate,
    *,
    reliances: Iterable[ArgId] = (),
) -> DeCAF:
    """Add a purpose-typed RecordGate on the Records side."""
    _ensure_fresh(framework, gate.id)
    new_rels = tuple(Reliance(src, gate.id) for src in reliances)
    return _admit(
        DeCAF(
            arguments=framework.arguments | {gate.id},
            attacks=framework.attacks,
            records=framework.records,
            record_gates=(*framework.record_gates, gate),
            composites=framework.composites,
            choice_hubs=framework.choice_hubs,
            hub_gates=framework.hub_gates,
            reliances=(*framework.reliances, *new_rels),
            argument_types=framework.argument_types,
            template_refs=framework.template_refs,
        )
    )


def add_composite(
    framework: DeCAF,
    gate: CompositeGate,
    *,
    reliances: Iterable[ArgId] = (),
) -> DeCAF:
    """Add a CompositeGate on the Records side combining RecordGates/Composites."""
    _ensure_fresh(framework, gate.id)
    new_rels = tuple(Reliance(src, gate.id) for src in reliances)
    return _admit(
        DeCAF(
            arguments=framework.arguments | {gate.id},
            attacks=framework.attacks,
            records=framework.records,
            record_gates=framework.record_gates,
            composites=(*framework.composites, gate),
            choice_hubs=framework.choice_hubs,
            hub_gates=framework.hub_gates,
            reliances=(*framework.reliances, *new_rels),
            argument_types=framework.argument_types,
            template_refs=framework.template_refs,
        )
    )


def add_choice_option(
    framework: DeCAF,
    hub_id: HubId,
    option_id: ArgId,
    *,
    hub_type: str = "action_choice",
    reliances: Iterable[ArgId] = (),
    template_refs: Mapping[str, ArgId] | None = None,
) -> DeCAF:
    """Create a ChoiceHub (if new) or append an option to an existing ChoiceHub (no E!)."""
    _ensure_fresh(framework, option_id)
    existing = next((h for h in framework.choice_hubs if h.id == hub_id), None)
    if existing is None:
        _ensure_fresh(framework, hub_id)
        updated_hubs = (*framework.choice_hubs, ChoiceHub(hub_id, (option_id,), hub_type))
    else:
        if hub_type and hub_type != existing.hub_type:
            raise MoveError(
                f"choice hub {hub_id!r} has type {existing.hub_type!r}, not {hub_type!r}"
            )
        new_hub = ChoiceHub(existing.id, (*existing.options, option_id), existing.hub_type)
        updated_hubs = tuple(new_hub if h.id == hub_id else h for h in framework.choice_hubs)
    new_rels = tuple(Reliance(src, option_id) for src in reliances)
    types = dict(framework.argument_types)
    types[option_id] = existing.hub_type if existing is not None else hub_type
    trefs = {k: dict(v) for k, v in framework.template_refs.items()}
    if template_refs:
        trefs[option_id] = dict(template_refs)
    return _admit(
        DeCAF(
            arguments=framework.arguments | {option_id},
            attacks=framework.attacks,
            records=framework.records,
            record_gates=framework.record_gates,
            composites=framework.composites,
            choice_hubs=updated_hubs,
            hub_gates=framework.hub_gates,
            reliances=(*framework.reliances, *new_rels),
            argument_types=types,
            template_refs=trefs,
        )
    )


def add_hub_gate(
    framework: DeCAF,
    gate: HubGate,
    target_id: ArgId,
    *,
    edge_kind: str = "attack",
) -> DeCAF:
    """Add a 1-to-1 HubGate in the Reply Forest (strictly beta: option_id -> bool)."""
    _ensure_fresh(framework, gate.id)
    if edge_kind not in ("attack", "reliance"):
        raise MoveError(f"edge_kind must be 'attack' or 'reliance', got {edge_kind!r}")
    attacks = (
        (*framework.attacks, AttackEdge(gate.id, target_id))
        if edge_kind == "attack"
        else framework.attacks
    )
    reliances = (
        (*framework.reliances, Reliance(gate.id, target_id))
        if edge_kind == "reliance"
        else framework.reliances
    )
    return _admit(
        DeCAF(
            arguments=framework.arguments | {gate.id},
            attacks=attacks,
            records=framework.records,
            record_gates=framework.record_gates,
            composites=framework.composites,
            choice_hubs=framework.choice_hubs,
            hub_gates=(*framework.hub_gates, gate),
            reliances=reliances,
            argument_types=framework.argument_types,
            template_refs=framework.template_refs,
        )
    )


def annotate_gate(
    framework: DeCAF,
    gate_id: ArgId,
    key: object,
    value: bool,
) -> DeCAF:
    """Append a single blank (`UNDEC`) mapping to a HubGate or BetaLookup RecordGate.

    Strictly forbids overwriting an existing key or overriding a non-UNDEC `on_unknown`
    policy (to modify or delete a decided mapping, attack the gate and create a new one).
    """
    if type(value) is not bool:
        raise MoveError(f"annotate_gate value must be bool, got {value!r}")

    hub_gate = next((g for g in framework.hub_gates if g.id == gate_id), None)
    if hub_gate is not None:
        if not isinstance(key, str):
            raise MoveError("HubGate annotation key must be an option ArgId string")
        if key in hub_gate.beta:
            raise MoveError(
                f"HubGate {gate_id!r} already maps {key!r}; attack the gate and create a new one"
            )
        updated_hg = HubGate(
            hub_gate.id,
            hub_gate.source_hub,
            hub_gate.template,
            {**hub_gate.beta, key: value},
        )
        return _admit(
            DeCAF(
                arguments=framework.arguments,
                attacks=framework.attacks,
                records=framework.records,
                record_gates=framework.record_gates,
                composites=framework.composites,
                choice_hubs=framework.choice_hubs,
                hub_gates=tuple(
                    updated_hg if g.id == gate_id else g for g in framework.hub_gates
                ),
                reliances=framework.reliances,
                argument_types=framework.argument_types,
                template_refs=framework.template_refs,
            )
        )

    rec_gate = next((g for g in framework.record_gates if g.id == gate_id), None)
    if rec_gate is not None:
        spec = rec_gate.matcher_spec
        if spec is None or not hasattr(spec, "annotate"):
            raise MoveError(
                f"RecordGate {gate_id!r} does not expose an append-only beta lookup table"
            )
        new_spec, new_classifier = spec.annotate(key, value)
        updated_rg = RecordGate(
            id=rec_gate.id,
            record_id=rec_gate.record_id,
            scope=rec_gate.scope,
            template=rec_gate.template,
            classifier=new_classifier,
            require_complete=rec_gate.require_complete,
            purpose=rec_gate.purpose,
            matcher_spec=new_spec,
        )
        return _admit(
            DeCAF(
                arguments=framework.arguments,
                attacks=framework.attacks,
                records=framework.records,
                record_gates=tuple(
                    updated_rg if g.id == gate_id else g for g in framework.record_gates
                ),
                composites=framework.composites,
                choice_hubs=framework.choice_hubs,
                hub_gates=framework.hub_gates,
                reliances=framework.reliances,
                argument_types=framework.argument_types,
                template_refs=framework.template_refs,
            )
        )

    raise MoveError(f"unknown gate {gate_id!r}")


def add_reply(
    framework: DeCAF,
    arg_id: ArgId,
    target_id: ArgId | None = None,
    *,
    mutual: bool = False,
    reliances: Iterable[ArgId] = (),
    argument_type: str | None = None,
    template_refs: Mapping[str, ArgId] | None = None,
) -> DeCAF:
    """Append a fresh root argument or reply attack (one-way or mutual rebut) with reliances."""
    _ensure_fresh(framework, arg_id)
    new_attacks: list[AttackEdge] = []
    if target_id is not None:
        if target_id not in framework.arguments:
            raise MoveError(f"unknown attack target {target_id!r}")
        new_attacks.append(AttackEdge(arg_id, target_id, mutual=mutual))
        if mutual:
            new_attacks.append(AttackEdge(target_id, arg_id, mutual=True))
    elif mutual:
        raise MoveError("mutual reply requires target_id")
    new_rels = tuple(Reliance(src, arg_id) for src in reliances)
    types = dict(framework.argument_types)
    if argument_type is not None:
        types[arg_id] = argument_type
    trefs = {k: dict(v) for k, v in framework.template_refs.items()}
    if template_refs:
        trefs[arg_id] = dict(template_refs)
    return _admit(
        DeCAF(
            arguments=framework.arguments | {arg_id},
            attacks=(*framework.attacks, *new_attacks),
            records=framework.records,
            record_gates=framework.record_gates,
            composites=framework.composites,
            choice_hubs=framework.choice_hubs,
            hub_gates=framework.hub_gates,
            reliances=(*framework.reliances, *new_rels),
            argument_types=types,
            template_refs=trefs,
        )
    )


@dataclass(frozen=True, slots=True)
class MoveEvent:
    kind: str
    payload: Mapping[str, object] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "payload", MappingProxyType(dict(self.payload)))


def apply_move(framework: DeCAF, event: MoveEvent) -> DeCAF:
    """Apply one serialised MoveEvent to a DeCAF."""
    p = event.payload
    match event.kind:
        case "record":
            var_raw = p.get("variable")
            subj_raw = p.get("subject")
            return add_record(
                framework,
                str(p["record_id"]),
                variable=var_raw if isinstance(var_raw, str) else None,
                subject=subj_raw if isinstance(subj_raw, str) else None,
            )
        case "entry":
            rank_val = p.get("rank")
            rels = p.get("reliances", ())
            assert isinstance(rels, Iterable)
            return add_entry(
                framework,
                str(p["record_id"]),
                str(p["entry_id"]),
                value=p.get("value"),
                rank=rank_val if isinstance(rank_val, (int, float, Fraction)) else None,
                metadata=p.get("metadata"),
                reliances=tuple(str(r) for r in rels),
            )
        case "missing_gap":
            rank_val = p.get("rank")
            return add_missing_gap(
                framework,
                str(p["record_id"]),
                str(p["gap_id"]),
                rank=rank_val if isinstance(rank_val, (int, float, Fraction)) else None,
                metadata=p.get("metadata"),
            )
        case "supersede":
            br = p.get("bar_rank")
            er = p.get("entry_rank")
            return add_supersede(
                framework,
                str(p["record_id"]),
                str(p["bar_id"]),
                str(p["entry_id"]),
                value=p.get("value"),
                bar_rank=br if isinstance(br, (int, float, Fraction)) else None,
                entry_rank=er if isinstance(er, (int, float, Fraction)) else None,
                scheme=str(p.get("scheme", "supersede")),
                metadata=p.get("metadata"),
            )
        case "open_inquiry":
            rk = p.get("rank")
            brk = p.get("bar_rank")
            pl = p.get("pending_lock_id")
            sb = p.get("supersede_bar_id")
            return open_inquiry(
                framework,
                str(p["record_id"]),
                str(p["inquiry_id"]),
                pending_lock_id=str(pl) if pl is not None else None,
                value=p.get("value"),
                rank=rk if isinstance(rk, (int, float, Fraction)) else None,
                metadata=p.get("metadata"),
                supersede_bar_id=str(sb) if sb is not None else None,
                bar_rank=brk if isinstance(brk, (int, float, Fraction)) else None,
                bar_scheme=str(p.get("bar_scheme", "supersede")),
            )
        case "confirm_inquiry":
            return confirm_inquiry(
                framework,
                str(p["record_id"]),
                str(p["inquiry_id"]),
                str(p["confirm_id"]),
                value=p.get("value"),
                metadata=p.get("metadata"),
            )
        case "refute_inquiry":
            return refute_inquiry(
                framework,
                str(p["record_id"]),
                str(p["inquiry_id"]),
                str(p["refute_id"]),
            )
        case "record_gate":
            clf = p["classifier"]
            assert callable(clf)
            classifier: Callable[[RecordEntry], Label] = clf
            rels = p.get("reliances", ())
            assert isinstance(rels, Iterable)
            gate = RecordGate(
                id=str(p["gate_id"]),
                record_id=str(p["record_id"]),
                scope=RecordScope(str(p.get("scope", RecordScope.ACTIVE))),
                template=RecordTemplate(str(p.get("template", RecordTemplate.ALL))),
                classifier=classifier,
                require_complete=bool(p.get("require_complete", False)),
                purpose=str(p.get("purpose", "")),
                matcher_spec=p.get("matcher_spec"),
            )
            return add_record_gate(framework, gate, reliances=tuple(str(r) for r in rels))
        case "composite":
            inps = p["inputs"]
            assert isinstance(inps, Iterable)
            weights_raw = p.get("weights", {})
            assert isinstance(weights_raw, Mapping)
            weights: dict[str, int | float | Fraction] = {
                str(k): v for k, v in weights_raw.items()
            }
            thr = p.get("threshold")
            rels = p.get("reliances", ())
            assert isinstance(rels, Iterable)
            cgate = CompositeGate(
                id=str(p["gate_id"]),
                template=CompositeTemplate(str(p["template"])),
                inputs=tuple(str(i) for i in inps),
                weights=weights,
                threshold=thr if isinstance(thr, (int, float, Fraction)) else None,
                purpose=str(p.get("purpose", "")),
            )
            return add_composite(framework, cgate, reliances=tuple(str(r) for r in rels))
        case "choice_option":
            rels = p.get("reliances", ())
            assert isinstance(rels, Iterable)
            trefs = p.get("template_refs")
            return add_choice_option(
                framework,
                str(p["hub_id"]),
                str(p["option_id"]),
                hub_type=str(p.get("hub_type", "action_choice")),
                reliances=tuple(str(r) for r in rels),
                template_refs=dict(trefs) if isinstance(trefs, Mapping) else None,
            )
        case "hub_gate":
            beta_raw = p.get("beta", {})
            assert isinstance(beta_raw, Mapping)
            hgate = HubGate(
                id=str(p["gate_id"]),
                source_hub=str(p["source_hub"]),
                template=HubTemplate(str(p.get("template", HubTemplate.ALL))),
                beta={str(k): bool(v) for k, v in beta_raw.items()},
            )
            return add_hub_gate(
                framework,
                hgate,
                str(p["target_id"]),
                edge_kind=str(p.get("edge_kind", "attack")),
            )
        case "annotate":
            return annotate_gate(
                framework,
                str(p["gate_id"]),
                p["key"],
                bool(p["value"]),
            )
        case "reply":
            target = p.get("target_id")
            rels = p.get("reliances", ())
            assert isinstance(rels, Iterable)
            atype = p.get("argument_type")
            trefs = p.get("template_refs")
            return add_reply(
                framework,
                str(p["arg_id"]),
                str(target) if target is not None else None,
                mutual=bool(p.get("mutual", False)),
                reliances=tuple(str(r) for r in rels),
                argument_type=str(atype) if atype is not None else None,
                template_refs=dict(trefs) if isinstance(trefs, Mapping) else None,
            )
    raise MoveError(f"unknown MoveEvent kind {event.kind!r}")


def replay(events: Iterable[MoveEvent], initial: DeCAF | None = None) -> DeCAF:
    """Deterministically replay a prefix or full sequence of MoveEvents."""
    fw = DeCAF() if initial is None else initial
    for event in events:
        fw = apply_move(fw, event)
    return fw
