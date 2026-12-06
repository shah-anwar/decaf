"""The Table 1 abstraction and single-choice template semantics."""

from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
from typing import Final

from .errors import DecafError
from .types import ArgId, Choice, DependencyTemplate, Gate, Hub, HubState, HubTemplate, Label

__all__ = [
    "dependency_value",
    "fixed_choice_value",
    "hub_state",
    "hub_value",
    "is_resolution_template",
    "option_value",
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


def is_resolution_template(template: HubTemplate | DependencyTemplate) -> bool:
    return isinstance(template, DependencyTemplate) or template in _RESOLUTION_HUB_TEMPLATES


def hub_state(hub: Hub, labels: Mapping[ArgId, Label]) -> HubState:
    survivors = frozenset(arg for arg in hub.options if labels[arg] is not OUT)
    clean = frozenset(arg for arg in survivors if labels[arg] is IN)
    exhaustive = bool(clean) and (
        hub.exhaustiveness is None or labels[hub.exhaustiveness] is IN
    )
    worlds: frozenset[Choice] = survivors if exhaustive else survivors | {None}
    return HubState(survivors, clean, exhaustive, worlds)


def option_value(value: str | bool | None, emitters: Mapping[str, Label]) -> Label:
    if isinstance(value, str):
        return emitters[value]
    if value is None:
        return UNDEC
    return IN if value else OUT


def hub_value(template: HubTemplate, state: HubState, values: Mapping[ArgId, Label]) -> Label:
    survivors, clean, exhaustive = state.survivors, state.clean, state.exhaustive
    match template:
        case HubTemplate.ALL | HubTemplate.ABSENCE_V:
            label = UNDEC
            if not survivors or all(values[arg] is OUT for arg in survivors):
                label = OUT
            elif exhaustive and all(values[arg] is IN for arg in survivors):
                label = IN
            return label if template is HubTemplate.ALL else label.complement()
        case HubTemplate.PRESENCE | HubTemplate.ABSENCE:
            label = IN if exhaustive else OUT if not survivors else UNDEC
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
        case _:
            raise DecafError(f"{template} has no fixed-choice semantics")


def dependency_value(gate: Gate, labels: Mapping[ArgId, Label]) -> Label:
    values = [labels[arg] for arg in gate.dependencies]
    match gate.template:
        case DependencyTemplate.DEP_ALL:
            return OUT if OUT in values else UNDEC if UNDEC in values else IN
        case DependencyTemplate.DEP_ANY | DependencyTemplate.DEP_NONE:
            label = IN if IN in values else UNDEC if UNDEC in values else OUT
            return label if gate.template is DependencyTemplate.DEP_ANY else label.complement()
        case DependencyTemplate.AT_LEAST:
            assert gate.threshold is not None
            lower = values.count(IN)
            if lower >= gate.threshold:
                return IN
            return OUT if lower + values.count(UNDEC) < gate.threshold else UNDEC
        case DependencyTemplate.WSUM:
            assert gate.threshold is not None
            # Interpret float inputs by their decimal spelling, as in the JSON log.
            # This keeps threshold decisions independent of float summation order.
            threshold = (
                Fraction(str(gate.threshold))
                if isinstance(gate.threshold, float)
                else gate.threshold
            )
            minimum = maximum = Fraction(0)
            for arg, value in zip(gate.dependencies, values, strict=True):
                if value is OUT:
                    continue
                weight = gate.weights[arg]
                amount = Fraction(str(weight)) if isinstance(weight, float) else weight
                maximum += amount
                if value is IN:
                    minimum += amount
            return IN if minimum >= threshold else OUT if maximum < threshold else UNDEC
        case _:
            raise DecafError(f"{gate.template} is not a dependency template")
