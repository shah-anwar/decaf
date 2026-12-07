"""Definition 5 transactions and a JSON-compatible event log."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass, replace
from itertools import islice
from typing import Literal, cast

from .errors import MoveError, WellFormednessError
from .types import AttackEdge, DeCAF, DependencyTemplate, Gate, Hub, HubTemplate, Reliance
from .validation import validate

__all__ = [
    "MoveEvent",
    "add_dependency",
    "add_gate",
    "add_option",
    "add_reply",
    "add_rival",
    "annotate_gate",
    "apply_move",
    "replay",
]

MoveKind = Literal["reply", "dependency", "rival", "option", "gate", "annotate"]
EdgeKind = Literal["attack", "reliance"]


def _admit(framework: DeCAF) -> DeCAF:
    try:
        validate(framework)
    except WellFormednessError as error:
        raise MoveError(str(error)) from error
    return framework


def _fresh(framework: DeCAF, arg_id: str) -> None:
    if not arg_id or arg_id in framework.arguments:
        raise MoveError(f"argument id must be fresh and nonempty: {arg_id!r}")


def _existing(framework: DeCAF, target_id: str) -> None:
    if target_id not in framework.arguments:
        raise MoveError(f"target must be an earlier argument: {target_id!r}")


def _create_hub(framework: DeCAF, hub: Hub) -> DeCAF:
    (arg_id,) = hub.options
    _fresh(framework, arg_id)
    if not hub.id or any(old.id == hub.id for old in framework.hubs):
        raise MoveError(f"hub id must be fresh and nonempty: {hub.id!r}")
    return replace(
        framework,
        arguments=framework.arguments | {arg_id},
        hubs=(*framework.hubs, hub),
        argument_types={**framework.argument_types, arg_id: hub.hub_type},
    )


def add_reply(
    framework: DeCAF,
    arg_id: str,
    target_id: str | None = None,
    *,
    mutual: bool = False,
    reliances: Iterable[str] = (),
    new_1hubs: Iterable[Hub] = (),
    arg_type: str | None = None,
) -> DeCAF:
    """Append a fresh root or reply, optionally declaring 1-Hubs in the same step."""
    _fresh(framework, arg_id)
    attacks = framework.attacks
    if target_id is not None:
        _existing(framework, target_id)
        attacks += (AttackEdge(arg_id, target_id, mutual),)
        if mutual:
            attacks += (AttackEdge(target_id, arg_id, True),)
    elif mutual:
        raise MoveError("a mutual reply needs an earlier target")
    types = dict(framework.argument_types)
    if arg_type is not None:
        types[arg_id] = arg_type
    candidate = replace(
        framework,
        arguments=framework.arguments | {arg_id},
        attacks=attacks,
        argument_types=types,
    )
    for hub in new_1hubs:
        if not hub.is_one_hub:
            raise MoveError("an atomic dependency must be a 1-Hub")
        candidate = _create_hub(candidate, hub)
    links = tuple(Reliance(source, arg_id) for source in reliances)
    return _admit(replace(candidate, reliances=candidate.reliances + links))


def add_dependency(framework: DeCAF, hub_id: str, arg_id: str, hub_type: str) -> DeCAF:
    return _admit(_create_hub(framework, Hub(hub_id, (arg_id,), hub_type, beta={arg_id: True})))


def _append_member(
    framework: DeCAF,
    hub: Hub,
    arg_id: str,
    hub_type: str | None,
    exhaustiveness_id: str | None,
    beta_value: bool | None,
) -> DeCAF:
    _fresh(framework, arg_id)
    if hub_type is not None and hub_type != hub.hub_type:
        raise MoveError(f"argument type must match hub {hub.id!r}")
    arguments = framework.arguments | {arg_id}
    epsilon = hub.exhaustiveness
    if len(hub.options) == 1:
        epsilon = f"ε:{hub.id}" if exhaustiveness_id is None else exhaustiveness_id
        _fresh(framework, epsilon)
        if epsilon == arg_id:
            raise MoveError("option and exhaustiveness ids must be distinct")
        arguments |= {epsilon}
    elif exhaustiveness_id is not None:
        raise MoveError("exhaustiveness is created when the second option arrives")
    beta = hub.beta
    if beta is not None:
        if type(beta_value) is not bool:
            raise MoveError("a rival must declare a Boolean value")
        beta = {**beta, arg_id: beta_value}
    updated = replace(hub, options=(*hub.options, arg_id), exhaustiveness=epsilon, beta=beta)
    return _admit(
        replace(
            framework,
            arguments=arguments,
            hubs=tuple(updated if old.id == hub.id else old for old in framework.hubs),
            argument_types={**framework.argument_types, arg_id: hub.hub_type},
        )
    )


def add_rival(
    framework: DeCAF,
    hub_id: str,
    arg_id: str,
    beta_value: bool,
    *,
    hub_type: str | None = None,
    exhaustiveness_id: str | None = None,
) -> DeCAF:
    hub = next((hub for hub in framework.hubs if hub.id == hub_id), None)
    if hub is None or not hub.is_dependency:
        raise MoveError(f"rival requires an existing dependency hub: {hub_id!r}")
    return _append_member(framework, hub, arg_id, hub_type, exhaustiveness_id, beta_value)


def add_option(
    framework: DeCAF,
    hub_id: str,
    arg_id: str,
    *,
    hub_type: str | None = None,
    exhaustiveness_id: str | None = None,
) -> DeCAF:
    hub = next((hub for hub in framework.hubs if hub.id == hub_id), None)
    if hub is None:
        if not hub_type or exhaustiveness_id is not None:
            raise MoveError("a first option needs a hub type and cannot create exhaustiveness")
        return _admit(_create_hub(framework, Hub(hub_id, (arg_id,), hub_type)))
    if hub.is_dependency:
        raise MoveError("append a dependency option with the rival move")
    return _append_member(framework, hub, arg_id, hub_type, exhaustiveness_id, None)


def add_gate(
    framework: DeCAF, gate_id: str, target_id: str, edge_kind: EdgeKind, spec: Gate
) -> DeCAF:
    _fresh(framework, gate_id)
    _existing(framework, target_id)
    if gate_id != spec.id:
        raise MoveError("gate spec id must match the new argument id")
    attacks, reliances = framework.attacks, framework.reliances
    if edge_kind == "attack":
        attacks += (AttackEdge(gate_id, target_id),)
    elif edge_kind == "reliance":
        reliances += (Reliance(gate_id, target_id),)
    else:
        raise MoveError(f"unknown gate edge kind: {edge_kind!r}")
    return _admit(
        replace(
            framework,
            arguments=framework.arguments | {gate_id},
            gates=(*framework.gates, spec),
            attacks=attacks,
            reliances=reliances,
        )
    )


def annotate_gate(
    framework: DeCAF, gate_id: str, option_id: str, value: str | bool
) -> DeCAF:
    """Append-only extension of a hub gate's partial value map for an unannotated option."""
    gate = next((g for g in framework.gates if g.id == gate_id), None)
    if gate is None or not isinstance(gate.template, HubTemplate) or gate.source_hub is None:
        raise MoveError(f"annotate requires an existing hub gate: {gate_id!r}")
    hub = next((h for h in framework.hubs if h.id == gate.source_hub), None)
    if hub is None or option_id not in hub.options:
        raise MoveError(f"option {option_id!r} does not belong to hub {gate.source_hub!r}")
    if option_id in gate.beta:
        raise MoveError(f"gate {gate_id!r} already annotates option {option_id!r}")
    if not isinstance(value, bool):
        dep = next((h for h in framework.hubs if h.id == value), None)
        if dep is None or not dep.is_dependency:
            raise MoveError(f"annotation must be a Boolean or dependency hub id: {value!r}")
    updated = replace(gate, beta={**gate.beta, option_id: value})
    return _admit(
        replace(
            framework,
            gates=tuple(updated if old.id == gate_id else old for old in framework.gates),
        )
    )


@dataclass(frozen=True, slots=True)
class MoveEvent:
    """One append-only transaction. ``to_dict`` produces its JSON wire record."""

    kind: MoveKind
    arg_id: str
    target_id: str | None = None
    hub_id: str | None = None
    hub_type: str | None = None
    exhaustiveness_id: str | None = None
    beta_value: bool | None = None
    mutual: bool = False
    reliances: tuple[str, ...] = ()
    new_1hubs: tuple[Hub, ...] = ()
    arg_type: str | None = None
    edge_kind: EdgeKind | None = None
    spec: Gate | None = None
    option_id: str | None = None
    annotation_value: str | bool | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "reliances", tuple(self.reliances))
        object.__setattr__(self, "new_1hubs", tuple(self.new_1hubs))

    def to_dict(self) -> dict[str, object]:
        return {
            "kind": self.kind,
            "arg_id": self.arg_id,
            "target_id": self.target_id,
            "hub_id": self.hub_id,
            "hub_type": self.hub_type,
            "exhaustiveness_id": self.exhaustiveness_id,
            "beta_value": self.beta_value,
            "mutual": self.mutual,
            "reliances": list(self.reliances),
            "arg_type": self.arg_type,
            "new_1hubs": [
                {
                    "id": hub.id,
                    "options": list(hub.options),
                    "hub_type": hub.hub_type,
                    "exhaustiveness": hub.exhaustiveness,
                    "beta": dict(hub.beta) if hub.beta is not None else None,
                }
                for hub in self.new_1hubs
            ],
            "edge_kind": self.edge_kind,
            "spec": None
            if self.spec is None
            else {
                "id": self.spec.id,
                "template": self.spec.template.value,
                "source_hub": self.spec.source_hub,
                "beta": dict(self.spec.beta),
                "dependencies": list(self.spec.dependencies),
                "weights": dict(self.spec.weights),
                "threshold": self.spec.threshold,
            },
            "option_id": self.option_id,
            "annotation_value": self.annotation_value,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, object]) -> MoveEvent:
        try:
            kind = data["kind"]
            if kind not in ("reply", "dependency", "rival", "option", "gate", "annotate"):
                raise ValueError("unknown move kind")
            edge_kind = data.get("edge_kind")
            if edge_kind not in (None, "attack", "reliance"):
                raise ValueError("unknown gate edge kind")
            raw_spec = data.get("spec")
            spec = None if raw_spec is None else _decode_gate(raw_spec)
            hubs = data.get("new_1hubs", [])
            if not isinstance(hubs, list):
                raise ValueError("new_1hubs must be an array")
            raw_ann = data.get("annotation_value")
            if raw_ann is not None and not isinstance(raw_ann, (bool, str)):
                raise ValueError("annotation_value must be a Boolean, string, or null")
            return cls(
                kind,
                _required_str(data["arg_id"]),
                target_id=_maybe_str(data.get("target_id")),
                hub_id=_maybe_str(data.get("hub_id")),
                hub_type=_maybe_str(data.get("hub_type")),
                exhaustiveness_id=_maybe_str(data.get("exhaustiveness_id")),
                beta_value=_maybe_bool(data.get("beta_value")),
                mutual=_required_bool(data.get("mutual", False)),
                reliances=_strings(data.get("reliances", [])),
                new_1hubs=tuple(_decode_hub(raw) for raw in hubs),
                arg_type=_maybe_str(data.get("arg_type")),
                edge_kind=edge_kind,
                spec=spec,
                option_id=_maybe_str(data.get("option_id")),
                annotation_value=raw_ann,
            )
        except (AttributeError, KeyError, TypeError, ValueError) as error:
            raise MoveError(f"invalid move record: {error}") from error


def _required_str(value: object) -> str:
    if not isinstance(value, str):
        raise ValueError("expected a string")
    return value


def _maybe_str(value: object) -> str | None:
    return None if value is None else _required_str(value)


def _required_bool(value: object) -> bool:
    if not isinstance(value, bool):
        raise ValueError("expected a Boolean")
    return value


def _maybe_bool(value: object) -> bool | None:
    return None if value is None else _required_bool(value)


def _strings(value: object) -> tuple[str, ...]:
    if not isinstance(value, list):
        raise ValueError("expected an array")
    return tuple(_required_str(item) for item in value)


def _object(value: object) -> dict[str, object]:
    if not isinstance(value, dict):
        raise ValueError("expected an object")
    return {_required_str(key): item for key, item in value.items()}


def _number(value: object) -> int | float:
    if type(value) not in (int, float):
        raise ValueError("expected a number")
    return cast(int | float, value)


def _decode_hub(value: object) -> Hub:
    data = _object(value)
    beta = data.get("beta")
    return Hub(
        _required_str(data["id"]),
        _strings(data["options"]),
        _required_str(data["hub_type"]),
        _maybe_str(data.get("exhaustiveness")),
        None if beta is None else {key: _required_bool(v) for key, v in _object(beta).items()},
    )


def _decode_gate(value: object) -> Gate:
    data = _object(value)
    name = _required_str(data["template"])
    template: HubTemplate | DependencyTemplate
    try:
        template = HubTemplate(name)
    except ValueError:
        template = DependencyTemplate(name)
    threshold = data.get("threshold")
    beta = {
        key: v if isinstance(v, bool) else _required_str(v)
        for key, v in _object(data.get("beta", {})).items()
    }
    return Gate(
        _required_str(data["id"]),
        template,
        _maybe_str(data.get("source_hub")),
        beta,
        _strings(data.get("dependencies", [])),
        {key: _number(v) for key, v in _object(data.get("weights", {})).items()},
        None if threshold is None else _number(threshold),
    )


def apply_move(framework: DeCAF, event: MoveEvent) -> DeCAF:
    kind = event.kind
    if kind == "reply":
        return add_reply(
            framework,
            event.arg_id,
            event.target_id,
            mutual=event.mutual,
            reliances=event.reliances,
            new_1hubs=event.new_1hubs,
            arg_type=event.arg_type,
        )
    if kind == "gate" and event.target_id is not None and event.edge_kind and event.spec:
        return add_gate(framework, event.arg_id, event.target_id, event.edge_kind, event.spec)
    if (
        kind == "annotate"
        and event.option_id is not None
        and event.annotation_value is not None
    ):
        return annotate_gate(framework, event.arg_id, event.option_id, event.annotation_value)
    if event.hub_id is not None:
        if kind == "dependency" and event.hub_type is not None:
            return add_dependency(framework, event.hub_id, event.arg_id, event.hub_type)
        if kind == "option":
            return add_option(
                framework,
                event.hub_id,
                event.arg_id,
                hub_type=event.hub_type,
                exhaustiveness_id=event.exhaustiveness_id,
            )
        if kind == "rival" and event.beta_value is not None:
            return add_rival(
                framework,
                event.hub_id,
                event.arg_id,
                event.beta_value,
                hub_type=event.hub_type,
                exhaustiveness_id=event.exhaustiveness_id,
            )
    raise MoveError(f"missing or invalid fields for {kind!r} event")


def replay(events: Iterable[MoveEvent], *, prefix: int | None = None) -> DeCAF:
    """Replay exactly the first ``prefix`` events, or the whole stream when omitted."""
    if prefix is not None and prefix < 0:
        raise MoveError("prefix length must be non-negative")
    framework = DeCAF()
    count = 0
    for event in islice(events, prefix):
        framework = apply_move(framework, event)
        count += 1
    if prefix is not None and count != prefix:
        raise MoveError("prefix length exceeds the event log")
    return framework
