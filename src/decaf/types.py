"""Immutable vocabulary for frameworks, hub states, and evaluation results."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from enum import StrEnum
from types import MappingProxyType

__all__ = [
    "ArgId",
    "AttackEdge",
    "Choice",
    "DeCAF",
    "DependencyTemplate",
    "EvaluationResult",
    "Gate",
    "Hub",
    "HubId",
    "HubState",
    "HubTemplate",
    "Label",
    "Reliance",
    "WorldTrace",
]

ArgId = str
HubId = str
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


class HubTemplate(StrEnum):
    ALL = "ALL"
    PRESENCE = "PRESENCE"
    ABSENCE = "ABSENCE"
    ABSENCE_V = "ABSENCE_V"
    SETTLED = "SETTLED"
    CONTESTED = "CONTESTED"
    PRECAUTIONARY_ANY = "PRECAUTIONARY_ANY"


class DependencyTemplate(StrEnum):
    DEP_ALL = "DEP_ALL"
    DEP_ANY = "DEP_ANY"
    DEP_NONE = "DEP_NONE"
    AT_LEAST = "AT_LEAST"
    WSUM = "WSUM"


@dataclass(frozen=True, slots=True)
class AttackEdge:
    source: ArgId
    target: ArgId
    mutual: bool = False


@dataclass(frozen=True, slots=True)
class Reliance:
    source: HubId | ArgId
    target: ArgId


@dataclass(frozen=True, slots=True)
class Hub:
    id: HubId
    options: tuple[ArgId, ...]
    hub_type: str
    exhaustiveness: ArgId | None = None
    beta: Mapping[ArgId, bool] | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "options", tuple(self.options))
        if self.beta is not None:
            object.__setattr__(self, "beta", MappingProxyType(dict(self.beta)))

    @property
    def is_dependency(self) -> bool:
        return self.beta is not None

    @property
    def is_one_hub(self) -> bool:
        return (
            len(self.options) == 1
            and self.beta is not None
            and self.beta.get(self.options[0]) is True
        )


@dataclass(frozen=True, slots=True)
class Gate:
    id: ArgId
    template: HubTemplate | DependencyTemplate
    source_hub: HubId | None = None
    beta: Mapping[ArgId, HubId | bool] = field(default_factory=dict)
    dependencies: tuple[ArgId, ...] = ()
    weights: Mapping[ArgId, int | float] = field(default_factory=dict)
    threshold: int | float | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "beta", MappingProxyType(dict(self.beta)))
        object.__setattr__(self, "dependencies", tuple(self.dependencies))
        object.__setattr__(self, "weights", MappingProxyType(dict(self.weights)))


@dataclass(frozen=True, slots=True)
class DeCAF:
    arguments: frozenset[ArgId] = frozenset()
    attacks: tuple[AttackEdge, ...] = ()
    hubs: tuple[Hub, ...] = ()
    gates: tuple[Gate, ...] = ()
    reliances: tuple[Reliance, ...] = ()
    argument_types: Mapping[ArgId, str] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "arguments", frozenset(self.arguments))
        for name in ("attacks", "hubs", "gates", "reliances"):
            object.__setattr__(self, name, tuple(getattr(self, name)))
        object.__setattr__(self, "argument_types", MappingProxyType(dict(self.argument_types)))


@dataclass(frozen=True, slots=True)
class HubState:
    survivors: frozenset[ArgId]
    clean: frozenset[ArgId]
    exhaustive: bool
    worlds: frozenset[Choice]

    def __post_init__(self) -> None:
        object.__setattr__(self, "survivors", frozenset(self.survivors))
        object.__setattr__(self, "clean", frozenset(self.clean))
        object.__setattr__(self, "worlds", frozenset(self.worlds))


@dataclass(frozen=True, slots=True)
class WorldTrace:
    """One component's run, with labels and states projected onto its cone."""

    choices: Mapping[HubId, Choice]
    labels: Mapping[ArgId, Label]
    emitter_labels: Mapping[HubId, Label]
    template_values: Mapping[ArgId, Label]
    hub_states: Mapping[HubId, HubState]

    def __post_init__(self) -> None:
        for name in ("choices", "labels", "emitter_labels", "template_values", "hub_states"):
            object.__setattr__(self, name, MappingProxyType(dict(getattr(self, name))))


@dataclass(frozen=True, slots=True)
class EvaluationResult:
    """Internal labels, display labels, and conditioning metadata.

    ``world_count`` counts completed component passes. The baseline costs zero
    conditioned passes. ``budget_undec`` identifies undecided labels in an
    omitted cone that may benefit from a larger budget.
    """

    labels: Mapping[ArgId, Label]
    display_labels: Mapping[ArgId, Label]
    emitter_labels: Mapping[HubId, Label]
    template_values: Mapping[ArgId, Label]
    hub_states: Mapping[HubId, HubState]
    conditioning_set: frozenset[HubId] = frozenset()
    world_count: int = 0
    budget_exhausted: bool = False
    budget_undec: frozenset[ArgId] = frozenset()
    world_traces: tuple[WorldTrace, ...] = ()

    def __post_init__(self) -> None:
        for name in (
            "labels",
            "display_labels",
            "emitter_labels",
            "template_values",
            "hub_states",
        ):
            object.__setattr__(self, name, MappingProxyType(dict(getattr(self, name))))
        object.__setattr__(self, "conditioning_set", frozenset(self.conditioning_set))
        object.__setattr__(self, "budget_undec", frozenset(self.budget_undec))
        object.__setattr__(self, "world_traces", tuple(self.world_traces))

    @property
    def internal_labels(self) -> Mapping[ArgId, Label]:
        return self.labels

    @property
    def hub_committed_labels(self) -> Mapping[ArgId, Label]:
        return self.display_labels
