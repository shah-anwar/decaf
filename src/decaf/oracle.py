"""Independent brute-force implementation of Definition 8 for small frameworks."""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from fractions import Fraction
from graphlib import TopologicalSorter
from itertools import product
from types import MappingProxyType

from .errors import DecafError
from .types import Choice, DeCAF, DependencyTemplate, Gate, HubTemplate, Label
from .validation import validate

__all__ = ["OracleResult", "Resolution", "enumerate_resolutions", "evaluate_oracle"]

_Vertex = tuple[str, str]
_Pair = tuple[str, str]


@dataclass(frozen=True, slots=True)
class Resolution:
    orientations: tuple[_Pair, ...]
    completions: Mapping[_Pair, bool]
    choices: Mapping[str, Choice]
    labels: Mapping[str, Label]

    def __post_init__(self) -> None:
        object.__setattr__(self, "orientations", tuple(self.orientations))
        for field in ("completions", "choices", "labels"):
            object.__setattr__(self, field, MappingProxyType(dict(getattr(self, field))))


@dataclass(frozen=True, slots=True)
class OracleResult:
    labels: Mapping[str, Label]
    resolution_count: int

    def __post_init__(self) -> None:
        object.__setattr__(self, "labels", MappingProxyType(dict(self.labels)))


def _gate_truth(
    gate: Gate,
    accepted: Mapping[str, bool],
    choices: Mapping[str, Choice],
    emitters: Mapping[str, bool],
    completions: Mapping[_Pair, bool],
) -> bool:
    match gate.template:
        case DependencyTemplate.DEP_ALL:
            return all(accepted[arg] for arg in gate.dependencies)
        case DependencyTemplate.DEP_ANY:
            return any(accepted[arg] for arg in gate.dependencies)
        case DependencyTemplate.DEP_NONE:
            return not any(accepted[arg] for arg in gate.dependencies)
        case DependencyTemplate.AT_LEAST:
            assert gate.threshold is not None
            return sum(accepted[arg] for arg in gate.dependencies) >= gate.threshold
        case DependencyTemplate.WSUM:
            assert gate.threshold is not None
            threshold = gate.threshold
            if isinstance(threshold, float):
                return _weighted_total(gate, accepted) >= Fraction(str(threshold))
            return _weighted_total(gate, accepted) >= threshold

    assert gate.source_hub is not None
    choice = choices[gate.source_hub]
    if gate.template is HubTemplate.PRESENCE:
        return choice is not None
    if gate.template is HubTemplate.ABSENCE:
        return choice is None
    value = False
    if choice is not None:
        if choice not in gate.beta:
            value = completions[(gate.id, choice)]
        else:
            annotation = gate.beta[choice]
            value = annotation if isinstance(annotation, bool) else emitters[annotation]
    if gate.template is HubTemplate.ALL:
        return value
    assert gate.template is HubTemplate.ABSENCE_V
    return not value


def _weighted_total(gate: Gate, accepted: Mapping[str, bool]) -> Fraction:
    weights = (gate.weights[arg] for arg in gate.dependencies if accepted[arg])
    return sum(
        (Fraction(w) if isinstance(w, int) else Fraction(str(w)) for w in weights), Fraction(0)
    )


def _completions(
    framework: DeCAF,
    orientation: tuple[_Pair, ...],
    incoming: Mapping[str, list[str]],
    dependencies: Mapping[_Vertex, list[_Vertex]],
    missing: tuple[_Pair, ...],
) -> Iterator[Resolution]:
    schedule = tuple(TopologicalSorter(dependencies).static_order())
    hubs = {hub.id: hub for hub in framework.hubs}
    gates = {gate.id: gate for gate in framework.gates}
    gate_reliances: dict[str, list[str]] = {arg: [] for arg in framework.arguments}
    emitter_reliances: dict[str, list[str]] = {arg: [] for arg in framework.arguments}
    for link in framework.reliances:
        links = gate_reliances if link.source in gates else emitter_reliances
        links[link.target].append(link.source)

    for bits in product((False, True), repeat=len(missing)):
        completions = dict(zip(missing, bits, strict=True))
        stack: list[tuple[int, dict[str, bool], dict[str, Choice], dict[str, bool]]] = [
            (0, {}, {}, {})
        ]
        while stack:
            start, accepted, choices, emitters = stack.pop()
            for index in range(start, len(schedule)):
                kind, name = schedule[index]
                if kind == "arg":
                    gate = gates.get(name)
                    accepted[name] = (
                        not any(accepted[attacker] for attacker in incoming[name])
                        and all(accepted[source] for source in gate_reliances[name])
                        and all(emitters[source] for source in emitter_reliances[name])
                        and (
                            gate is None
                            or _gate_truth(gate, accepted, choices, emitters, completions)
                        )
                    )
                    continue

                hub = hubs[name]
                options: list[Choice] = [arg for arg in hub.options if accepted[arg]]
                if not options or (
                    hub.exhaustiveness is not None and not accepted[hub.exhaustiveness]
                ):
                    options.append(None)
                for choice in reversed(options[1:]):
                    branch = emitters.copy()
                    if hub.beta is not None:
                        branch[name] = choice is not None and hub.beta[choice]
                    stack.append(
                        (index + 1, accepted.copy(), {**choices, name: choice}, branch)
                    )
                choice = choices[name] = options[0]
                if hub.beta is not None:
                    emitters[name] = choice is not None and hub.beta[choice]
            yield Resolution(
                orientation,
                completions,
                choices,
                {arg: Label.IN if truth else Label.OUT for arg, truth in accepted.items()},
            )


def enumerate_resolutions(
    framework: DeCAF, *, max_resolutions: int = 200_000
) -> Iterator[Resolution]:
    """Enumerate strict orientations, all partial-map completions, and legal joint choices."""
    validate(framework)
    if type(max_resolutions) is not int or max_resolutions < 1:
        raise DecafError("max_resolutions must be a positive integer")
    resolution_hub_templates = (
        HubTemplate.ALL,
        HubTemplate.PRESENCE,
        HubTemplate.ABSENCE,
        HubTemplate.ABSENCE_V,
    )
    if any(
        isinstance(gate.template, HubTemplate) and gate.template not in resolution_hub_templates
        for gate in framework.gates
    ):
        raise DecafError("joint resolutions require resolution templates")

    hubs = {hub.id: hub for hub in framework.hubs}
    gates = {gate.id for gate in framework.gates}
    prerequisites: dict[_Vertex, list[_Vertex]] = {
        ("arg", arg): [] for arg in sorted(framework.arguments)
    }
    for hub in framework.hubs:
        prerequisites[("hub", hub.id)] = [("arg", arg) for arg in hub.options]
        if hub.exhaustiveness is not None:
            prerequisites[("hub", hub.id)].append(("arg", hub.exhaustiveness))
    for link in framework.reliances:
        kind = "arg" if link.source in gates else "hub"
        prerequisites[("arg", link.target)].append((kind, link.source))
    missing: list[_Pair] = []
    for gate in framework.gates:
        before = prerequisites[("arg", gate.id)]
        if gate.source_hub is not None:
            before.append(("hub", gate.source_hub))
            before.extend(
                ("hub", target) for target in gate.beta.values() if isinstance(target, str)
            )
            missing.extend(
                (gate.id, arg) for arg in hubs[gate.source_hub].options if arg not in gate.beta
            )
        else:
            before.extend(("arg", arg) for arg in gate.dependencies)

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
    """Intersect all two-valued argument labellings, including OUT verdicts."""
    consensus: dict[str, Label] = {}
    count = 0
    for resolution in enumerate_resolutions(framework, max_resolutions=max_resolutions):
        if count == 0:
            consensus.update(resolution.labels)
        else:
            for arg, label in resolution.labels.items():
                if consensus[arg] is not label:
                    consensus[arg] = Label.UNDEC
        count += 1
    return OracleResult(consensus, count)
