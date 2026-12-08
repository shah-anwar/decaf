"""Layer 2 Contend & agent builder ergonomics compiling cleanly to Layer 1 DeCAF."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field
from difflib import get_close_matches
from types import MappingProxyType
from typing import Any

from .errors import MoveError
from .evaluate import evaluate
from .moves import (
    add_choice_option,
    add_composite,
    add_entry,
    add_hub_gate,
    add_missing_gap,
    add_record,
    add_record_gate,
    add_reply,
    add_supersede,
    annotate_gate,
    confirm_inquiry,
    open_inquiry,
    refute_inquiry,
)
from .types import (
    ArgId,
    CompositeGate,
    CompositeTemplate,
    DeCAF,
    EntryKind,
    EvaluationResult,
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
)

__all__ = [
    "AndPredicate",
    "BetaLookup",
    "ComparisonPredicate",
    "EntryMetadata",
    "InquiryMetadata",
    "NotPredicate",
    "OrPredicate",
    "RecordMatcher",
    "add_requirement_slot",
    "apply_batch",
    "archived_inquiries",
    "get_or_create_record",
    "open_inquiries",
    "requirement_slot_id",
    "satisfy_slot",
    "search_gates",
    "search_records",
]


@dataclass(frozen=True, slots=True)
class EntryMetadata:
    """Immutable observation provenance & custom context attributes for Record Entries."""

    timestamp: float | int | str | None = None
    author: str | None = None
    source_kind: str | None = None
    source_ref: str | None = None
    attributes: Mapping[str, bool | int | float | str] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "attributes", MappingProxyType(dict(self.attributes)))


@dataclass(frozen=True, slots=True)
class InquiryMetadata:
    """Immutable routing & provenance metadata for Inquiries."""

    target: str | None = None
    author: str | None = None
    timestamp: float | int | str | None = None


def _extract_field(entry: RecordEntry, field_path: str) -> tuple[bool, object]:
    """Read an immutable field from a RecordEntry or its EntryMetadata."""
    if field_path == "arg_id":
        return True, entry.arg_id
    if field_path == "value":
        return (entry.value is not None), entry.value
    if field_path == "rank":
        return True, entry.rank
    meta = entry.metadata
    if meta is None:
        return False, None
    if field_path.startswith("attributes."):
        attr_key = field_path.split(".", 1)[1]
        if isinstance(meta, EntryMetadata):
            if attr_key in meta.attributes:
                return True, meta.attributes[attr_key]
            return False, None
        if isinstance(meta, Mapping) and attr_key in meta:
            return True, meta[attr_key]
        return False, None
    if hasattr(meta, field_path):
        val = getattr(meta, field_path)
        return (val is not None), val
    if isinstance(meta, Mapping) and field_path in meta:
        val = meta[field_path]
        return (val is not None), val
    return False, None


@dataclass(frozen=True, slots=True)
class ComparisonPredicate:
    """Pure 3-valued comparison over an Entry field (`value`, metadata, or `attributes.<k>`)."""

    field: str
    op: str
    operand: Any
    on_missing: Label = Label.UNDEC

    def __call__(self, entry: RecordEntry) -> Label:
        present, val = _extract_field(entry, self.field)
        if not present:
            return self.on_missing
        try:
            match self.op:
                case "==":
                    ok = bool(val == self.operand)
                case "!=":
                    ok = bool(val != self.operand)
                case "<":
                    ok = bool(val < self.operand)
                case "<=":
                    ok = bool(val <= self.operand)
                case ">":
                    ok = bool(val > self.operand)
                case ">=":
                    ok = bool(val >= self.operand)
                case "in":
                    ok = bool(val in self.operand)
                case "not_in":
                    ok = bool(val not in self.operand)
                case _:
                    raise MoveError(f"unsupported comparison operator {self.op!r}")
        except TypeError:
            return self.on_missing
        return Label.IN if ok else Label.OUT


@dataclass(frozen=True, slots=True)
class BetaLookup:
    """Explicit partial lookup table over an Entry field (append-only when on_unknown=UNDEC)."""

    on: str = "value"
    mapping: Mapping[Any, bool] = field(default_factory=dict)
    on_unknown: Label = Label.UNDEC

    def __post_init__(self) -> None:
        object.__setattr__(self, "mapping", MappingProxyType(dict(self.mapping)))

    def __call__(self, entry: RecordEntry) -> Label:
        present, val = _extract_field(entry, self.on)
        if not present or val not in self.mapping:
            return self.on_unknown
        return Label.IN if self.mapping[val] else Label.OUT

    def annotate(
        self, key: object, value: bool
    ) -> tuple[BetaLookup, Callable[[RecordEntry], Label]]:
        if self.on_unknown is not Label.UNDEC:
            raise MoveError(
                f"BetaLookup has on_unknown={self.on_unknown.value} (not UNDEC); "
                "attack the gate and create a replacement gate instead"
            )
        if key in self.mapping:
            raise MoveError(
                f"BetaLookup already maps {key!r}; "
                "attack the gate and create a replacement gate instead"
            )
        updated = BetaLookup(
            on=self.on,
            mapping={**self.mapping, key: value},
            on_unknown=self.on_unknown,
        )
        return updated, updated


@dataclass(frozen=True, slots=True)
class AndPredicate:
    """Kleene 3-valued conjunction of RecordMatchers."""

    children: tuple[RecordMatcher, ...]

    def __call__(self, entry: RecordEntry) -> Label:
        vals = [child(entry) for child in self.children]
        if any(v is Label.OUT for v in vals):
            return Label.OUT
        return Label.IN if all(v is Label.IN for v in vals) else Label.UNDEC


@dataclass(frozen=True, slots=True)
class OrPredicate:
    """Kleene 3-valued disjunction of RecordMatchers."""

    children: tuple[RecordMatcher, ...]

    def __call__(self, entry: RecordEntry) -> Label:
        vals = [child(entry) for child in self.children]
        if any(v is Label.IN for v in vals):
            return Label.IN
        return Label.OUT if all(v is Label.OUT for v in vals) else Label.UNDEC


@dataclass(frozen=True, slots=True)
class NotPredicate:
    """Kleene 3-valued negation of a RecordMatcher."""

    child: RecordMatcher

    def __call__(self, entry: RecordEntry) -> Label:
        return self.child(entry).complement()


RecordMatcher = ComparisonPredicate | BetaLookup | AndPredicate | OrPredicate | NotPredicate


def get_or_create_record(
    framework: DeCAF,
    variable: str,
    subject: str,
    *,
    record_id: RecordId | None = None,
    session_subject: str | None = None,
    allowed_subjects: Iterable[str] = ("hospital", "global"),
) -> tuple[DeCAF, RecordId]:
    """Find an existing Record by (variable, subject) or create it cleanly.

    If `session_subject` is provided, rejects accidental cross-patient subject mismatches
    unless `subject` is in `allowed_subjects`.
    """
    for rec in framework.records:
        if rec.variable == variable and rec.subject == subject:
            return framework, rec.id
    if (
        session_subject is not None
        and subject != session_subject
        and subject not in set(allowed_subjects)
    ):
        raise MoveError(
            f"MRN/subject guardrail: attempted to create Record({variable!r}, {subject!r}) "
            f"inside session scoped to {session_subject!r}"
        )
    rid = record_id or f"rec:{variable}:{subject}"
    return add_record(framework, rid, variable=variable, subject=subject), rid


def search_records(
    framework: DeCAF,
    *,
    query: str | None = None,
    variable: str | None = None,
    subject: str | None = None,
) -> tuple[Record, ...]:
    """Read-only search over Records by substring, variable, or subject."""
    q = query.lower() if query else None
    out: list[Record] = []
    for rec in framework.records:
        if variable is not None and rec.variable != variable:
            continue
        if subject is not None and rec.subject != subject:
            continue
        if q is not None:
            hay = f"{rec.id} {rec.variable or ''} {rec.subject or ''}".lower()
            if q not in hay:
                continue
        out.append(rec)
    return tuple(out)


def search_gates(
    framework: DeCAF,
    *,
    query: str | None = None,
    record_id: RecordId | None = None,
) -> tuple[RecordGate | CompositeGate, ...]:
    """Read-only search over Records-side RecordGates and CompositeGates."""
    q = query.lower() if query else None
    out: list[RecordGate | CompositeGate] = []
    for rg in framework.record_gates:
        if record_id is not None and rg.record_id != record_id:
            continue
        if q is not None and q not in f"{rg.id} {rg.purpose} {rg.record_id}".lower():
            continue
        out.append(rg)
    if record_id is None:
        for cg in framework.composites:
            if q is not None and q not in f"{cg.id} {cg.purpose}".lower():
                continue
            out.append(cg)
    return tuple(out)


def open_inquiries(
    framework: DeCAF,
    *,
    target: str | None = None,
    evaluation: EvaluationResult | None = None,
) -> tuple[tuple[RecordId, RecordEntry], ...]:
    """Query currently open Inquiries (where pending_lock is UNDEC), optionally by target board."""
    res = evaluate(framework) if evaluation is None else evaluation
    found: list[tuple[RecordId, RecordEntry]] = []
    for rec in framework.records:
        for entry in rec.entries:
            if (
                entry.kind is not EntryKind.INQUIRY
                or entry.pending_lock is None
                or res.labels[entry.pending_lock] is not Label.UNDEC
            ):
                continue
            if target is not None:
                meta = entry.metadata
                entry_target = meta.target if isinstance(meta, InquiryMetadata) else None
                if entry_target != target:
                    continue
            found.append((rec.id, entry))
    return tuple(found)


def archived_inquiries(
    framework: DeCAF,
    *,
    evaluation: EvaluationResult | None = None,
) -> tuple[tuple[RecordId, RecordEntry], ...]:
    """Query refuted/archived Inquiries (where inquiry entry q is OUT; still reopenable)."""
    res = evaluate(framework) if evaluation is None else evaluation
    found: list[tuple[RecordId, RecordEntry]] = []
    for rec in framework.records:
        for entry in rec.entries:
            if entry.kind is EntryKind.INQUIRY and res.labels[entry.arg_id] is Label.OUT:
                found.append((rec.id, entry))
    return tuple(found)


def requirement_slot_id(target_id: ArgId, slot_name: str) -> ArgId:
    """Canonical challenge-node ID for a Layer 2 RequirementSlot."""
    return f"req({target_id},{slot_name})"


def add_requirement_slot(
    framework: DeCAF,
    target_id: ArgId,
    slot_name: str,
    *,
    expected_type: str | None = None,
) -> tuple[DeCAF, ArgId]:
    """Add a permanent replaceable liveness RequirementSlot (`req(target, slot) -> target`)."""
    slot_id = requirement_slot_id(target_id, slot_name)
    fw = add_reply(
        framework,
        slot_id,
        target_id,
        argument_type=expected_type,
    )
    return fw, slot_id


def satisfy_slot(
    framework: DeCAF,
    target_id: ArgId,
    slot_name: str,
    satisfier_id: ArgId,
    *,
    via: ArgId | Iterable[ArgId],
) -> DeCAF:
    """Plug an external satisfier (`via ->> satisfier_id -> req(target, slot)`) into a slot."""
    slot_id = requirement_slot_id(target_id, slot_name)
    if slot_id not in framework.arguments:
        raise MoveError(
            f"requirement slot {slot_name!r} does not exist on {target_id!r} "
            f"(expected {slot_id!r})"
        )
    rels = (via,) if isinstance(via, str) else tuple(via)
    return add_reply(framework, satisfier_id, slot_id, reliances=rels)


def _suggest_missing(name: str, candidates: Iterable[str]) -> str:
    matches = get_close_matches(name, list(candidates), n=3, cutoff=0.5)
    if not matches:
        return ""
    return f" Did you mean: {', '.join(repr(m) for m in matches)}?"


def _resolve_refs(obj: Any, refs: Mapping[str, str]) -> Any:
    if isinstance(obj, str) and obj.startswith("$ref:"):
        key = obj[5:]
        if key not in refs:
            raise MoveError(f"unresolved batch reference {obj!r}")
        return refs[key]
    if isinstance(obj, list):
        return [_resolve_refs(item, refs) for item in obj]
    if isinstance(obj, tuple):
        return tuple(_resolve_refs(item, refs) for item in obj)
    if isinstance(obj, dict):
        return {k: _resolve_refs(v, refs) for k, v in obj.items()}
    return obj


def apply_batch(
    framework: DeCAF,
    steps: Iterable[Mapping[str, Any]],
    *,
    session_subject: str | None = None,
) -> tuple[DeCAF, dict[str, str]]:
    """Execute a flat ordered `$ref` batch atomically (all-or-nothing rollback on error).

    Supports auto `get_or_create_record` (+ optional auto Inquiry on missing raw Record)
    and smart "did you mean?" fail-fast suggestions for missing Gate/Composite IDs.
    """
    current = framework
    refs: dict[str, str] = {}
    for index, raw_step in enumerate(steps):
        step: dict[str, Any] = _resolve_refs(dict(raw_step), refs)
        op = step.get("op")
        step_name = step.get("as")
        try:
            if op == "get_or_create_record":
                current, rid = get_or_create_record(
                    current,
                    str(step["variable"]),
                    str(step["subject"]),
                    record_id=step.get("record_id"),
                    session_subject=session_subject,
                )
                if step.get("auto_inquiry") and not next(
                    r for r in current.records if r.id == rid
                ).entries:
                    inq_id = str(step.get("inquiry_id", f"inq:{step['variable']}:{step['subject']}"))
                    current = open_inquiry(
                        current,
                        rid,
                        inq_id,
                        metadata=step.get("inquiry_metadata"),
                    )
                created_id = rid
            elif op == "record":
                rid = str(step["record_id"])
                current = add_record(
                    current,
                    rid,
                    variable=step.get("variable"),
                    subject=step.get("subject"),
                )
                created_id = rid
            elif op == "entry":
                eid = str(step["entry_id"])
                current = add_entry(
                    current,
                    str(step["record_id"]),
                    eid,
                    value=step.get("value"),
                    rank=step.get("rank"),
                    metadata=step.get("metadata"),
                    reliances=step.get("reliances", ()),
                )
                created_id = eid
            elif op == "missing_gap":
                gid = str(step["gap_id"])
                current = add_missing_gap(
                    current,
                    str(step["record_id"]),
                    gid,
                    rank=step.get("rank"),
                    metadata=step.get("metadata"),
                )
                created_id = gid
            elif op == "supersede":
                eid = str(step["entry_id"])
                current = add_supersede(
                    current,
                    str(step["record_id"]),
                    str(step["bar_id"]),
                    eid,
                    value=step.get("value"),
                    bar_rank=step.get("bar_rank"),
                    entry_rank=step.get("entry_rank"),
                    scheme=str(step.get("scheme", "supersede")),
                    metadata=step.get("metadata"),
                )
                created_id = eid
            elif op == "open_inquiry":
                iq = str(step["inquiry_id"])
                current = open_inquiry(
                    current,
                    str(step["record_id"]),
                    iq,
                    pending_lock_id=step.get("pending_lock_id"),
                    value=step.get("value"),
                    rank=step.get("rank"),
                    metadata=step.get("metadata"),
                    supersede_bar_id=step.get("supersede_bar_id"),
                    bar_rank=step.get("bar_rank"),
                    bar_scheme=str(step.get("bar_scheme", "supersede")),
                )
                created_id = iq
            elif op == "confirm_inquiry":
                cid = str(step["confirm_id"])
                current = confirm_inquiry(
                    current,
                    str(step["record_id"]),
                    str(step["inquiry_id"]),
                    cid,
                    value=step.get("value"),
                    metadata=step.get("metadata"),
                )
                created_id = cid
            elif op == "refute_inquiry":
                rf = str(step["refute_id"])
                current = refute_inquiry(
                    current,
                    str(step["record_id"]),
                    str(step["inquiry_id"]),
                    rf,
                )
                created_id = rf
            elif op == "record_gate":
                gid = str(step["gate_id"])
                matcher = step.get("matcher")
                clf = step.get("classifier", matcher)
                if clf is None:
                    raise MoveError(f"record_gate {gid!r} requires matcher or classifier")
                gate = RecordGate(
                    id=gid,
                    record_id=str(step["record_id"]),
                    scope=RecordScope(step.get("scope", RecordScope.ACTIVE)),
                    template=RecordTemplate(step.get("template", RecordTemplate.ALL)),
                    classifier=clf,
                    require_complete=bool(step.get("require_complete", False)),
                    purpose=str(step.get("purpose", "")),
                    matcher_spec=matcher,
                )
                current = add_record_gate(current, gate, reliances=step.get("reliances", ()))
                created_id = gid
            elif op == "composite":
                gid = str(step["gate_id"])
                known_gates = {g.id for g in current.record_gates} | {
                    c.id for c in current.composites
                }
                for inp in step["inputs"]:
                    if inp not in known_gates:
                        hint = _suggest_missing(str(inp), known_gates)
                        raise MoveError(f"unknown composite input {inp!r}.{hint}")
                cgate = CompositeGate(
                    id=gid,
                    template=CompositeTemplate(step["template"]),
                    inputs=tuple(step["inputs"]),
                    weights=step.get("weights", {}),
                    threshold=step.get("threshold"),
                    purpose=str(step.get("purpose", "")),
                )
                current = add_composite(current, cgate, reliances=step.get("reliances", ()))
                created_id = gid
            elif op == "choice_option":
                oid = str(step["option_id"])
                current = add_choice_option(
                    current,
                    str(step["hub_id"]),
                    oid,
                    hub_type=str(step.get("hub_type", "action_choice")),
                    reliances=step.get("reliances", ()),
                    template_refs=step.get("template_refs"),
                )
                created_id = oid
            elif op == "hub_gate":
                gid = str(step["gate_id"])
                hgate = HubGate(
                    id=gid,
                    source_hub=HubId(step["source_hub"]),
                    template=HubTemplate(step.get("template", HubTemplate.ALL)),
                    beta=step.get("beta", {}),
                )
                current = add_hub_gate(
                    current,
                    hgate,
                    str(step["target_id"]),
                    edge_kind=str(step.get("edge_kind", "attack")),
                )
                created_id = gid
            elif op == "annotate":
                gid = str(step["gate_id"])
                current = annotate_gate(current, gid, step["key"], bool(step["value"]))
                created_id = gid
            elif op == "reply":
                aid = str(step["arg_id"])
                known_rel_sources = (
                    {g.id for g in current.record_gates}
                    | {c.id for c in current.composites}
                    | {h.id for h in current.hub_gates}
                )
                for src in step.get("reliances", ()):
                    if src not in known_rel_sources:
                        hint = _suggest_missing(str(src), known_rel_sources)
                        raise MoveError(f"unknown reliance source {src!r}.{hint}")
                current = add_reply(
                    current,
                    aid,
                    step.get("target_id"),
                    mutual=bool(step.get("mutual", False)),
                    reliances=step.get("reliances", ()),
                    argument_type=step.get("argument_type"),
                    template_refs=step.get("template_refs"),
                )
                created_id = aid
            elif op == "requirement_slot":
                current, created_id = add_requirement_slot(
                    current,
                    str(step["target_id"]),
                    str(step["slot_name"]),
                    expected_type=step.get("expected_type"),
                )
            elif op == "satisfy_slot":
                sid = str(step["satisfier_id"])
                current = satisfy_slot(
                    current,
                    str(step["target_id"]),
                    str(step["slot_name"]),
                    sid,
                    via=step["via"],
                )
                created_id = sid
            else:
                raise MoveError(f"unknown batch operation {op!r}")
        except MoveError as exc:
            raise MoveError(f"batch step {index} ({op!r}) failed: {exc}") from exc
        if step_name is not None:
            refs[str(step_name)] = created_id
    return current, refs
