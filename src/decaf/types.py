"""Immutable Layer 1 core vocabulary for DeCAF v0.7.0."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from enum import StrEnum
from fractions import Fraction
from types import MappingProxyType

__all__ = [
    "ArgId",
    "AttackEdge",
    "Choice",
    "ChoiceHub",
    "CompositeGate",
    "CompositeTemplate",
    "DeCAF",
    "EntryKind",
    "EvaluationResult",
    "HubGate",
    "HubId",
    "HubState",
    "HubTemplate",
    "Label",
    "Record",
    "RecordEntry",
    "RecordGate",
    "RecordId",
    "RecordScope",
    "RecordState",
    "RecordTemplate",
    "RecordWorld",
    "Reliance",
    "SupersedeBar",
    "WorldTrace",
]

ArgId = str
HubId = str
RecordId = str
Choice = ArgId | None


class Label(StrEnum):
    IN = "IN"
    OUT = "OUT"
    UNDEC = "UNDEC"

    def complement(self) -> Label:
        if self is Label.UNDEC:
            return self
        return Label.OUT if self is Label.IN else Label.IN

    def gamma(self) -> frozenset[Label]:
        if self is Label.UNDEC:
            return frozenset((Label.IN, Label.OUT))
        return frozenset((self,))

    def refines(self, other: Label) -> bool:
        return self.gamma() <= other.gamma()


class EntryKind(StrEnum):
    ENTRY = "ENTRY"
    INQUIRY = "INQUIRY"
    MISSING = "MISSING"


class RecordScope(StrEnum):
    ACTIVE = "ACTIVE"
    HISTORY = "HISTORY"


class RecordTemplate(StrEnum):
    ALL = "ALL"
    ANY = "ANY"
    NONE = "NONE"
    PRESENCE = "PRESENCE"
    ABSENCE = "ABSENCE"


class CompositeTemplate(StrEnum):
    ALL = "ALL"
    ANY = "ANY"
    NONE = "NONE"
    AT_LEAST = "AT_LEAST"
    WSUM = "WSUM"


class HubTemplate(StrEnum):
    ALL = "ALL"
    PRESENCE = "PRESENCE"
    ABSENCE = "ABSENCE"
    ABSENCE_V = "ABSENCE_V"
    SETTLED = "SETTLED"
    CONTESTED = "CONTESTED"
    PRECAUTIONARY_ANY = "PRECAUTIONARY_ANY"


def _to_fraction(value: int | float | Fraction) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if type(value) is int:
        return Fraction(value)
    if type(value) is float:
        return Fraction(str(value))
    raise TypeError(f"rank must be int, float, or Fraction; got {type(value).__name__}")


def _always_in(_entry: RecordEntry) -> Label:
    return Label.IN


@dataclass(frozen=True, slots=True)
class AttackEdge:
    source: ArgId
    target: ArgId
    mutual: bool = False


@dataclass(frozen=True, slots=True)
class Reliance:
    source: ArgId
    target: ArgId


@dataclass(frozen=True, slots=True)
class RecordEntry:
    arg_id: ArgId
    kind: EntryKind = EntryKind.ENTRY
    rank: Fraction = Fraction(0)
    pending_lock: ArgId | None = None
    value: object = None
    metadata: object = None

    def __post_init__(self) -> None:
        if not isinstance(self.rank, Fraction):
            object.__setattr__(self, "rank", _to_fraction(self.rank))


@dataclass(frozen=True, slots=True)
class SupersedeBar:
    arg_id: ArgId
    rank: Fraction
    scheme: str = "supersede"

    def __post_init__(self) -> None:
        if not isinstance(self.rank, Fraction):
            object.__setattr__(self, "rank", _to_fraction(self.rank))


@dataclass(frozen=True, slots=True)
class Record:
    id: RecordId
    entries: tuple[RecordEntry, ...] = ()
    supersedes: tuple[SupersedeBar, ...] = ()
    variable: str | None = None
    subject: str | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "entries", tuple(self.entries))
        object.__setattr__(self, "supersedes", tuple(self.supersedes))


@dataclass(frozen=True, slots=True)
class RecordGate:
    id: ArgId
    record_id: RecordId
    scope: RecordScope = RecordScope.ACTIVE
    template: RecordTemplate = RecordTemplate.ALL
    classifier: Callable[[RecordEntry], Label] = _always_in
    require_complete: bool = False
    purpose: str = ""
    matcher_spec: object = None


@dataclass(frozen=True, slots=True)
class CompositeGate:
    id: ArgId
    template: CompositeTemplate
    inputs: tuple[ArgId, ...]
    weights: Mapping[ArgId, int | float | Fraction] = field(default_factory=dict)
    threshold: int | float | Fraction | None = None
    purpose: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(self, "inputs", tuple(self.inputs))
        object.__setattr__(self, "weights", MappingProxyType(dict(self.weights)))


@dataclass(frozen=True, slots=True)
class ChoiceHub:
    id: HubId
    options: tuple[ArgId, ...]
    hub_type: str = "action_choice"

    def __post_init__(self) -> None:
        object.__setattr__(self, "options", tuple(self.options))


@dataclass(frozen=True, slots=True)
class HubGate:
    id: ArgId
    source_hub: HubId
    template: HubTemplate = HubTemplate.ALL
    beta: Mapping[ArgId, bool] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "beta", MappingProxyType(dict(self.beta)))


@dataclass(frozen=True, slots=True)
class DeCAF:
    arguments: frozenset[ArgId] = frozenset()
    attacks: tuple[AttackEdge, ...] = ()
    records: tuple[Record, ...] = ()
    record_gates: tuple[RecordGate, ...] = ()
    composites: tuple[CompositeGate, ...] = ()
    choice_hubs: tuple[ChoiceHub, ...] = ()
    hub_gates: tuple[HubGate, ...] = ()
    reliances: tuple[Reliance, ...] = ()
    argument_types: Mapping[ArgId, str] = field(default_factory=dict)
    template_refs: Mapping[ArgId, Mapping[str, ArgId]] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "arguments", frozenset(self.arguments))
        object.__setattr__(self, "attacks", tuple(self.attacks))
        object.__setattr__(self, "records", tuple(self.records))
        object.__setattr__(self, "record_gates", tuple(self.record_gates))
        object.__setattr__(self, "composites", tuple(self.composites))
        object.__setattr__(self, "choice_hubs", tuple(self.choice_hubs))
        object.__setattr__(self, "hub_gates", tuple(self.hub_gates))
        object.__setattr__(self, "reliances", tuple(self.reliances))
        object.__setattr__(self, "argument_types", MappingProxyType(dict(self.argument_types)))
        object.__setattr__(
            self,
            "template_refs",
            MappingProxyType(
                {arg: MappingProxyType(dict(refs)) for arg, refs in self.template_refs.items()}
            ),
        )


@dataclass(frozen=True, slots=True)
class HubState:
    survivors: frozenset[ArgId]
    clean: frozenset[ArgId]
    non_empty: bool
    worlds: frozenset[Choice]


@dataclass(frozen=True, slots=True)
class RecordState:
    active_survivors: frozenset[ArgId]
    active_clean: frozenset[ArgId]
    active_worlds: frozenset[Choice]
    history_survivors: frozenset[ArgId]
    history_clean: frozenset[ArgId]
    open_gaps: frozenset[ArgId]
    definite_gaps: frozenset[ArgId]
    open_inquiries: frozenset[ArgId]


@dataclass(frozen=True, slots=True)
class RecordWorld:
    active_choice: Choice
    entry_truths: Mapping[ArgId, bool] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "entry_truths", MappingProxyType(dict(self.entry_truths)))


@dataclass(frozen=True, slots=True)
class WorldTrace:
    choices: Mapping[HubId, Choice]
    record_worlds: Mapping[RecordId, RecordWorld]
    labels: Mapping[ArgId, Label]
    template_values: Mapping[ArgId, Label]
    hub_states: Mapping[HubId, HubState]
    record_states: Mapping[RecordId, RecordState]

    def __post_init__(self) -> None:
        for attr in (
            "choices",
            "record_worlds",
            "labels",
            "template_values",
            "hub_states",
            "record_states",
        ):
            object.__setattr__(self, attr, MappingProxyType(dict(getattr(self, attr))))


@dataclass(frozen=True, slots=True)
class EvaluationResult:
    labels: Mapping[ArgId, Label]
    display_labels: Mapping[ArgId, Label]
    template_values: Mapping[ArgId, Label]
    hub_states: Mapping[HubId, HubState]
    record_states: Mapping[RecordId, RecordState]
    conditioning_set: frozenset[str] = frozenset()
    world_count: int = 0
    budget_exhausted: bool = False
    budget_undec: frozenset[ArgId] = frozenset()
    world_traces: tuple[WorldTrace, ...] = ()

    def __post_init__(self) -> None:
        for attr in (
            "labels",
            "display_labels",
            "template_values",
            "hub_states",
            "record_states",
        ):
            object.__setattr__(self, attr, MappingProxyType(dict(getattr(self, attr))))
        object.__setattr__(self, "conditioning_set", frozenset(self.conditioning_set))
        object.__setattr__(self, "budget_undec", frozenset(self.budget_undec))
        object.__setattr__(self, "world_traces", tuple(self.world_traces))
