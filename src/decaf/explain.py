"""Well-founded backward explanations of argument labels using fixed connectives."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass

from .errors import DecafError
from .evaluate import evaluate, evaluate_conditioned, is_conditioning_set
from .flatten import _grounded_with_ranks
from .templates import is_resolution_template, option_value
from .types import (
    Choice,
    DeCAF,
    EvaluationResult,
    Hub,
    HubState,
    HubTemplate,
    Label,
    WorldTrace,
)
from .validation import validate

__all__ = ["ExplanationTree", "explain", "render_text"]

_Node = tuple[str, str]


@dataclass(frozen=True, slots=True)
class ExplanationTree:
    subject: str
    label: Label
    reason: str
    children: tuple[ExplanationTree, ...] = ()
    detail: str = ""


class _Walk:
    def __init__(
        self, framework: DeCAF, base: EvaluationResult, run: WorldTrace | None
    ) -> None:
        graph = validate(framework)
        self.gates, self.hubs = graph.gates, graph.hubs
        self.labels: Mapping[str, Label] = base.labels
        self.emitters: Mapping[str, Label] = base.emitter_labels
        self.values: Mapping[str, Label] = base.template_values
        self.states: Mapping[str, HubState] = base.hub_states
        self.budget_undec: frozenset[str] = base.budget_undec if run is None else frozenset()
        self.choices: Mapping[str, Choice] = {}
        if run is not None:
            self.labels = {**self.labels, **run.labels}
            self.emitters = {**self.emitters, **run.emitter_labels}
            self.values = {**self.values, **run.template_values}
            self.states = {**self.states, **run.hub_states}
            self.choices = run.choices
        self.attacks: dict[str, list[tuple[str, bool]]] = {
            arg: [] for arg in framework.arguments
        }
        self.links: dict[str, list[str]] = {arg: [] for arg in framework.arguments}
        for edge in framework.attacks:
            self.attacks[edge.target].append((edge.source, edge.mutual))
        for link in framework.reliances:
            self.links[link.target].append(link.source)

        # Compute per-tree grounded justification ranks so every OUT witness
        # has strictly lower rank, guaranteeing acyclic well-founded traces.
        tree_attacks: dict[str, list[tuple[_Node, _Node]]] = {
            root: [] for root in graph.trees
        }
        tree_gates: dict[str, list[str]] = {root: [] for root in graph.trees}
        tree_emitters: dict[str, set[str]] = {root: set() for root in graph.trees}
        tree_helpers: dict[str, list[_Node]] = {root: [] for root in graph.trees}
        for edge in framework.attacks:
            root = graph.tree_of[edge.source]
            tree_attacks[root].append((("arg", edge.source), ("arg", edge.target)))
        for gate in framework.gates:
            root = graph.tree_of[gate.id]
            tree_gates[root].append(gate.id)
            tree_attacks[root].append((("virtual", gate.id), ("arg", gate.id)))
        for link in framework.reliances:
            root = graph.tree_of[link.target]
            if link.source in graph.gates:
                helper = ("gate reliance", link.source)
                tree_helpers[root].append(helper)
                tree_attacks[root].append((("arg", link.source), helper))
            else:
                helper = ("emitter reliance", link.source)
                tree_emitters[root].add(link.source)
            tree_attacks[root].append((helper, ("arg", link.target)))

        self.ranks: dict[str, int] = {}
        for root, members in graph.trees.items():
            fixed: dict[_Node, Label] = {
                ("emitter reliance", source): self.emitters[source].complement()
                for source in tree_emitters[root]
            }
            for gate_id in tree_gates[root]:
                fixed[("virtual", gate_id)] = self.values[gate_id].complement()
            arguments = [("arg", arg) for arg in members]
            _, local_ranks = _grounded_with_ranks(
                (*arguments, *tree_helpers[root], *fixed),
                tree_attacks[root],
                fixed,
            )
            for arg in members:
                if ("arg", arg) in local_ranks:
                    self.ranks[arg] = local_ranks[("arg", arg)]

    def argument(self, arg: str, seen: frozenset[str] = frozenset()) -> ExplanationTree:
        label = self.labels[arg]
        if arg in seen:
            return ExplanationTree(arg, label, "open mutual rebut")
        seen = seen | {arg}
        attacks = sorted(self.attacks[arg])
        links = sorted(self.links[arg])
        gate = self.gates.get(arg)
        if label is Label.OUT:
            my_rank = self.ranks.get(arg)
            cases: list[tuple[int, str, str]] = []
            for source, _ in attacks:
                if self.labels[source] is Label.IN:
                    src_rank = self.ranks.get(source)
                    if my_rank is None or (src_rank is not None and src_rank < my_rank):
                        cases.append((src_rank if src_rank is not None else 0, "attack", source))
            for source in links:
                if self.support_label(source) is Label.OUT:
                    if source in self.gates:
                        src_rank = self.ranks.get(source)
                        if my_rank is None or (src_rank is not None and src_rank < my_rank):
                            cases.append(
                                (src_rank if src_rank is not None else 0, "reliance", source)
                            )
                    else:
                        cases.append((0, "reliance", source))
            if gate is not None and self.values[arg] is Label.OUT:
                cases.append((0, "criterion", arg))
            _, kind, source = min(cases)
            if kind == "criterion":
                return ExplanationTree(arg, label, "argument", (self.criterion(arg, seen),))
            cause = (
                self.argument(source, seen) if kind == "attack" else self.support(source, seen)
            )
            return ExplanationTree(
                arg, label, "argument", (ExplanationTree(source, cause.label, kind, (cause,)),)
            )

        children = []
        if gate is not None and (label is Label.IN or self.values[arg] is Label.UNDEC):
            children.append(self.criterion(arg, seen))
        for source, mutual in attacks:
            if label is Label.UNDEC and self.labels[source] is not Label.UNDEC:
                continue
            if mutual and label is Label.UNDEC:
                children.append(ExplanationTree(source, Label.UNDEC, "open mutual rebut"))
            else:
                cause = self.argument(source, seen)
                children.append(ExplanationTree(source, cause.label, "attack", (cause,)))
        for source in links:
            if label is Label.IN or self.support_label(source) is Label.UNDEC:
                cause = self.support(source, seen)
                kind = "uncertain dependency" if label is Label.UNDEC and source not in self.gates else "reliance"
                children.append(ExplanationTree(source, cause.label, kind, (cause,)))
        if label is Label.UNDEC and arg in self.budget_undec:
            children.append(ExplanationTree(arg, Label.UNDEC, "budget incomplete"))
        return ExplanationTree(arg, label, "argument", tuple(children))

    def support_label(self, source: str) -> Label:
        return self.labels[source] if source in self.gates else self.emitters[source]

    def support(self, source: str, seen: frozenset[str]) -> ExplanationTree:
        if source in self.gates:
            return self.argument(source, seen)
        hub = self.hubs[source]
        label = self.emitters[source]
        if hub.is_one_hub and source not in self.choices:
            return self.argument(hub.options[0], seen)
        children = self.options(hub, label, seen, HubTemplate.ALL)
        return ExplanationTree(source, label, "emitter", children, "ALL")

    def criterion(self, arg: str, seen: frozenset[str]) -> ExplanationTree:
        gate = self.gates[arg]
        label = self.values[arg]
        if gate.source_hub is None:
            children = [self.support(hub_id, seen) for hub_id in sorted(gate.dependencies)]
            return ExplanationTree(
                arg, label, "criterion", tuple(children), gate.template.value
            )
        hub = self.hubs[gate.source_hub]
        assert isinstance(gate.template, HubTemplate)
        options = self.options(hub, label, seen, gate.template, gate_id=arg)
        return ExplanationTree(arg, label, "criterion", options, gate.template.value)

    def options(
        self,
        hub: Hub,
        label: Label,
        seen: frozenset[str],
        template: HubTemplate,
        *,
        gate_id: str | None = None,
    ) -> tuple[ExplanationTree, ...]:
        current = self.states[hub.id]
        fixed = hub.id in self.choices and is_resolution_template(template)
        uses_values = template in (
            HubTemplate.ALL,
            HubTemplate.ABSENCE_V,
            HubTemplate.PRECAUTIONARY_ANY,
        )
        beta = hub.beta if gate_id is None else self.gates[gate_id].beta
        assert beta is not None
        children = []
        if not fixed and label is Label.UNDEC and len(current.survivors) >= 2:
            children.append(ExplanationTree(hub.id, Label.UNDEC, "competing hub choices"))
        for arg in sorted(hub.options):
            if arg not in current.survivors:
                children.append(
                    ExplanationTree(
                        arg, Label.OUT, "eliminated option", (self.argument(arg, seen),)
                    )
                )
                continue
            if fixed and arg != self.choices[hub.id]:
                continue
            evidence: list[ExplanationTree] = []
            if uses_values:
                annotation = beta.get(arg)
                value = option_value(annotation, self.emitters)
                if isinstance(annotation, str):
                    evidence.append(self.support(annotation, seen))
                else:
                    evidence.append(
                        ExplanationTree(
                            arg,
                            value,
                            "undefined annotation" if annotation is None else "annotation",
                        )
                    )
            evidence.append(self.argument(arg, seen))
            kind = "chosen option" if fixed else "surviving option"
            children.append(ExplanationTree(arg, self.labels[arg], kind, tuple(evidence)))
        if fixed and self.choices[hub.id] is None:
            children.append(ExplanationTree(hub.id, Label.OUT, "no option chosen"))

        if hub.exhaustiveness is not None and template in (
            HubTemplate.ALL,
            HubTemplate.ABSENCE_V,
            HubTemplate.PRESENCE,
            HubTemplate.ABSENCE,
        ):
            # Absence by elimination and ALL by all-false annotations do not use ε.
            positive = (
                label.complement()
                if template in (HubTemplate.ABSENCE_V, HubTemplate.ABSENCE)
                else label
            )
            needs_epsilon = positive is Label.IN or (
                positive is Label.UNDEC
                and bool(current.survivors)
                and self.labels[hub.exhaustiveness] is not Label.IN
            )
            if (not fixed and needs_epsilon) or (
                fixed and self.choices[hub.id] is None and current.survivors
            ):
                standing = self.argument(hub.exhaustiveness, seen)
                reason = (
                    "challenged exhaustiveness"
                    if standing.label is not Label.IN
                    else "exhaustiveness"
                )
                children.append(
                    ExplanationTree(hub.exhaustiveness, standing.label, reason, (standing,))
                )
        return (ExplanationTree(hub.id, label, "hub", tuple(children)),)


def explain(framework: DeCAF, result: EvaluationResult, arg: str) -> ExplanationTree:
    """Trace the reported internal label, using only the relevant component's runs."""
    if arg not in framework.arguments or arg not in result.labels:
        raise DecafError(f"unknown explanation argument: {arg!r}")
    if not result.conditioning_set:
        return _Walk(framework, result, None).argument(arg)
    traces = (
        result.world_traces
        or evaluate_conditioned(framework, result.conditioning_set, trace=True).world_traces
    )
    base = evaluate(framework)
    branches = []
    for run in traces:
        if arg in run.labels:
            choices = tuple(
                ExplanationTree(
                    hub,
                    Label.IN if choice is not None else Label.OUT,
                    "choice",
                    detail=choice if choice is not None else "",
                )
                for hub, choice in run.choices.items()
            )
            evidence = _Walk(framework, base, run).argument(arg)
            branches.append(ExplanationTree(arg, evidence.label, "world", (*choices, evidence)))
    if not branches:
        return _Walk(framework, result, None).argument(arg)
    if result.labels[arg] is Label.UNDEC and arg in result.budget_undec:
        branches.append(ExplanationTree(arg, Label.UNDEC, "budget incomplete"))
    exact = is_conditioning_set(framework, base, result.conditioning_set)
    reason = "conditioned" if exact else "approximate conditioned"
    return ExplanationTree(arg, result.labels[arg], reason, tuple(branches))


def render_text(tree: ExplanationTree, names: Mapping[str, str] | None = None) -> str:
    """Render a structured trace with optional human-readable argument and hub names."""
    glossary = names if names is not None else {}

    def clause(node: ExplanationTree) -> str:
        name = glossary.get(node.subject, node.subject)
        children = node.children
        match node.reason:
            case "argument":
                head = f"{name} is {node.label}"
                return head + (
                    " because " + " and ".join(clause(child) for child in children)
                    if children
                    else ""
                )
            case "attack":
                relation = (
                    "holds"
                    if node.label is Label.IN
                    else "is defeated"
                    if node.label is Label.OUT
                    else "is open"
                )
                return f"the objection {name} {relation}" + evidence(children[0])
            case "reliance" | "uncertain dependency":
                source = children[0]
                source_name = glossary.get(source.subject, source.subject)
                verb = (
                    "holds"
                    if source.label is Label.IN
                    else "fails"
                    if source.label is Label.OUT
                    else "is undecided"
                )
                return f"the required support {source_name} {verb}" + evidence(source)
            case "criterion" | "emitter":
                return f"the {node.detail} criterion is {node.label} for " + " and ".join(
                    clause(child) for child in children
                )
            case "hub":
                return name + " (" + ", and ".join(clause(child) for child in children) + ")"
            case "eliminated option" | "surviving option" | "chosen option":
                status = {
                    "eliminated option": "is ruled out",
                    "surviving option": "survives",
                    "chosen option": "is chosen",
                }
                details = (*children[:-1], *children[-1].children)
                suffix = (
                    " (" + " and ".join(clause(child) for child in details) + ")"
                    if details
                    else ""
                )
                return f"{name} {status[node.reason]}" + suffix
            case "exhaustiveness":
                return f"the option list {name} is {node.label}" + evidence(children[0])
            case "challenged exhaustiveness":
                return (
                    f"exhaustiveness {name} is challenged ({node.label})" + evidence(children[0])
                )
            case "competing hub choices":
                return f"{name} has multiple surviving options"
            case "budget incomplete":
                return f"{name} may become decided under additional conditioning"
            case "open mutual rebut":
                return f"the mutual rebut with {name} remains open"
            case "undefined annotation":
                return f"{name} has no value annotation"
            case "annotation":
                return f"its annotated value is {node.label}"
            case "no option chosen":
                return "no option is chosen"
            case "choice":
                return (
                    f"with {glossary.get(node.detail, node.detail)}"
                    if node.detail
                    else f"with no choice in {name}"
                )
            case "world":
                return (
                    " and ".join(clause(child) for child in children[:-1])
                    + ", "
                    + clause(children[-1])
                )
            case "conditioned":
                runs = [clause(child) for child in children]
                return f"{name} is {node.label} across the admissible runs. " + ". ".join(
                    run[0].upper() + run[1:] for run in runs
                )
            case "approximate conditioned":
                runs = [clause(child) for child in children]
                return (
                    f"{name} is {node.label} across the sound approximate runs "
                    "(which may include worlds not realised by any joint resolution). "
                    + ". ".join(run[0].upper() + run[1:] for run in runs)
                )
        raise DecafError(f"unknown explanation rule: {node.reason!r}")

    def evidence(node: ExplanationTree) -> str:
        return (
            " (" + " and ".join(clause(child) for child in node.children) + ")"
            if node.children
            else ""
        )

    return clause(tree) + "."
