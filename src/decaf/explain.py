"""Deterministic ranked backward explanations for DeCAF v0.7.0."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass

from .errors import DecafError
from .flatten import _grounded_with_ranks
from .templates import classify_entry
from .types import (
    ArgId,
    DeCAF,
    EntryKind,
    EvaluationResult,
    HubState,
    Label,
    RecordScope,
    RecordState,
    WorldTrace,
)
from .validation import MacroGraph, validate

__all__ = ["ExplanationTree", "explain", "render_text"]


@dataclass(frozen=True, slots=True)
class ExplanationTree:
    target: str
    label: Label
    kind: str
    detail: str
    children: tuple[ExplanationTree, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "children", tuple(self.children))


def _name(arg: str, names: Mapping[str, str]) -> str:
    return names.get(arg, arg)


def _tree_ranks(
    framework: DeCAF,
    graph: MacroGraph,
    labels: Mapping[str, Label],
    template_values: Mapping[str, Label],
    tree_root: str,
) -> dict[str, int]:
    tree_args = graph.trees[tree_root]
    arg_set = set(tree_args)
    attacks: list[tuple[tuple[str, str], tuple[str, str]]] = []
    helpers: list[tuple[str, str]] = []
    fixed: dict[tuple[str, str], Label] = {}

    for edge in framework.attacks:
        if edge.source in arg_set and edge.target in arg_set:
            attacks.append((("arg", edge.source), ("arg", edge.target)))
    for arg in tree_args:
        if arg in graph.record_gates or arg in graph.composites or arg in graph.hub_gates:
            vnode = ("virtual", arg)
            fixed[vnode] = template_values[arg].complement()
            attacks.append((vnode, ("arg", arg)))
    for rel in framework.reliances:
        if rel.target not in arg_set:
            continue
        if rel.source in graph.hub_gates:
            helper = ("hub_gate_rel", rel.source)
            helpers.append(helper)
            attacks.append((("arg", rel.source), helper))
            attacks.append((helper, ("arg", rel.target)))
        else:
            helper = ("ext_rel", rel.source)
            fixed[helper] = labels[rel.source].complement()
            attacks.append((helper, ("arg", rel.target)))

    nodes = [("arg", a) for a in tree_args] + helpers + list(fixed)
    _, ranks = _grounded_with_ranks(nodes, attacks, fixed)
    return {a: ranks.get(("arg", a), 10**9) for a in tree_args}


def explain(
    framework: DeCAF,
    result: EvaluationResult,
    target: ArgId,
    *,
    names: Mapping[str, str] | None = None,
) -> ExplanationTree:
    """Build a deterministic, finite, well-founded backward explanation tree."""
    graph = validate(framework)
    if target not in framework.arguments:
        raise DecafError(f"unknown argument {target!r}")
    label_names = names or {}

    if result.world_traces and target in result.labels:
        # Check whether target lies inside the conditioned cone (appears in traces).
        in_traces = [tr for tr in result.world_traces if target in tr.labels]
        if in_traces:
            children = tuple(
                _explain_trace_world(framework, graph, result, tr, target, label_names)
                for tr in in_traces
            )
            detail = (
                f"{_name(target, label_names)} is {result.labels[target].value} "
                f"across {len(in_traces)} conditioned world(s)"
            )
            return ExplanationTree(
                target=target,
                label=result.labels[target],
                kind="conditioned",
                detail=detail,
                children=children,
            )

    return _explain_single(
        framework,
        graph,
        result.labels,
        result.template_values,
        result.hub_states,
        result.record_states,
        target,
        label_names,
        frozenset(),
        result.budget_undec,
    )


def _explain_trace_world(
    framework: DeCAF,
    graph: MacroGraph,
    base: EvaluationResult,
    trace: WorldTrace,
    target: ArgId,
    names: Mapping[str, str],
) -> ExplanationTree:
    merged_labels = {**base.labels, **trace.labels}
    merged_values = {**base.template_values, **trace.template_values}
    merged_hubs = {**base.hub_states, **trace.hub_states}
    merged_recs = {**base.record_states, **trace.record_states}
    parts: list[str] = []
    for hid, ch in sorted(trace.choices.items()):
        parts.append(f"{_name(hid, names)}={'none' if ch is None else _name(ch, names)}")
    for rid, rw in sorted(trace.record_worlds.items()):
        ch = rw.active_choice
        parts.append(f"{_name(rid, names)}={'none' if ch is None else _name(ch, names)}")
    prefix = ", ".join(parts) if parts else "world"
    child = _explain_single(
        framework,
        graph,
        merged_labels,
        merged_values,
        merged_hubs,
        merged_recs,
        target,
        names,
        frozenset(),
        frozenset(),
    )
    return ExplanationTree(
        target=target,
        label=merged_labels[target],
        kind="world",
        detail=f"With {prefix}, {_name(target, names)} is {merged_labels[target].value}",
        children=(child,),
    )


def _explain_single(
    framework: DeCAF,
    graph: MacroGraph,
    labels: Mapping[str, Label],
    template_values: Mapping[str, Label],
    hub_states: Mapping[str, HubState],
    record_states: Mapping[str, RecordState],
    target: ArgId,
    names: Mapping[str, str],
    seen: frozenset[ArgId],
    budget_undec: frozenset[ArgId],
) -> ExplanationTree:
    label = labels[target]
    if target in seen:
        return ExplanationTree(
            target, label, "cycle_guard", f"{_name(target, names)} ({label.value})"
        )
    seen = seen | {target}

    incoming = sorted(e.source for e in framework.attacks if e.target == target)
    rels = sorted(r.source for r in framework.reliances if r.target == target)
    ranks = _tree_ranks(framework, graph, labels, template_values, graph.tree_of[target])
    my_rank = ranks[target]

    if label is Label.OUT:
        # Cite an IN attacker of strictly lower rank (well-founded!), or failed reliance/gate.
        in_att = [a for a in incoming if labels[a] is Label.IN and ranks.get(a, 10**9) < my_rank]
        if in_att:
            chosen = in_att[0]
            return ExplanationTree(
                target,
                label,
                "attacked",
                f"{_name(target, names)} is OUT because {_name(chosen, names)} attacks it",
                (
                    _explain_single(
                        framework,
                        graph,
                        labels,
                        template_values,
                        hub_states,
                        record_states,
                        chosen,
                        names,
                        seen,
                        budget_undec,
                    ),
                ),
            )
        out_rels = [r for r in rels if labels[r] is Label.OUT]
        if out_rels:
            chosen = out_rels[0]
            return ExplanationTree(
                target,
                label,
                "reliance_failed",
                f"{_name(target, names)} is OUT because reliance {_name(chosen, names)} is OUT",
                (
                    _explain_single(
                        framework,
                        graph,
                        labels,
                        template_values,
                        hub_states,
                        record_states,
                        chosen,
                        names,
                        seen,
                        budget_undec,
                    ),
                ),
            )
        if target in template_values and template_values[target] is Label.OUT:
            return _explain_gate(
                framework,
                graph,
                labels,
                template_values,
                hub_states,
                record_states,
                target,
                names,
                seen,
                budget_undec,
            )

    if label is Label.IN:
        children: list[ExplanationTree] = []
        if target in template_values:
            children.append(
                _explain_gate(
                    framework,
                    graph,
                    labels,
                    template_values,
                    hub_states,
                    record_states,
                    target,
                    names,
                    seen,
                    budget_undec,
                )
            )
        for src in rels:
            children.append(
                _explain_single(
                    framework,
                    graph,
                    labels,
                    template_values,
                    hub_states,
                    record_states,
                    src,
                    names,
                    seen,
                    budget_undec,
                )
            )
        for att in incoming:
            if ranks.get(att, 10**9) < my_rank:
                children.append(
                    _explain_single(
                        framework,
                        graph,
                        labels,
                        template_values,
                        hub_states,
                        record_states,
                        att,
                        names,
                        seen,
                        budget_undec,
                    )
                )
        detail = (
            f"{_name(target, names)} is IN (unattacked)"
            if not children
            else f"{_name(target, names)} is IN because all requirements hold and attackers are OUT"
        )
        return ExplanationTree(target, label, "accepted", detail, tuple(children))

    # UNDEC
    if target in budget_undec:
        return ExplanationTree(
            target,
            label,
            "budget_undec",
            f"{_name(target, names)} is UNDEC (conditioning pass budget exhausted)",
        )
    # Check open Inquiry lock.
    for rec in framework.records:
        for entry in rec.entries:
            if entry.arg_id == target and entry.kind is EntryKind.INQUIRY:
                return ExplanationTree(
                    target,
                    label,
                    "open_inquiry",
                    f"{_name(target, names)} is UNDEC (open inquiry on {_name(rec.id, names)})",
                )
    if target in template_values and template_values[target] is Label.UNDEC:
        return _explain_gate(
            framework,
            graph,
            labels,
            template_values,
            hub_states,
            record_states,
            target,
            names,
            seen,
            budget_undec,
        )
    undec_att = [a for a in incoming if labels[a] is Label.UNDEC]
    if undec_att:
        return ExplanationTree(
            target,
            label,
            "undec_attacker",
            f"{_name(target, names)} is UNDEC because attacker {_name(undec_att[0], names)} is UNDEC",
        )
    undec_rel = [r for r in rels if labels[r] is Label.UNDEC]
    if undec_rel:
        return ExplanationTree(
            target,
            label,
            "undec_reliance",
            f"{_name(target, names)} is UNDEC because reliance {_name(undec_rel[0], names)} is UNDEC",
            (
                _explain_single(
                    framework,
                    graph,
                    labels,
                    template_values,
                    hub_states,
                    record_states,
                    undec_rel[0],
                    names,
                    seen,
                    budget_undec,
                ),
            ),
        )
    return ExplanationTree(target, label, "undec", f"{_name(target, names)} is UNDEC")


def _explain_gate(
    framework: DeCAF,
    graph: MacroGraph,
    labels: Mapping[str, Label],
    template_values: Mapping[str, Label],
    hub_states: Mapping[str, HubState],
    record_states: Mapping[str, RecordState],
    gate_id: ArgId,
    names: Mapping[str, str],
    seen: frozenset[ArgId],
    budget_undec: frozenset[ArgId],
) -> ExplanationTree:
    val = template_values[gate_id]
    if gate_id in graph.record_gates:
        rg = graph.record_gates[gate_id]
        rec = graph.records[rg.record_id]
        rstate = record_states[rg.record_id]
        active_surv = rstate.active_survivors
        hist_surv = rstate.history_survivors
        open_gaps = rstate.open_gaps
        open_inqs = rstate.open_inquiries
        scope_entries = active_surv if rg.scope is RecordScope.ACTIVE else hist_surv
        extra = ""
        if rg.scope is RecordScope.HISTORY and rg.require_complete and open_gaps:
            extra = f"; open MISSING gap(s): {', '.join(sorted(open_gaps))}"
        elif open_inqs:
            extra = f"; open inquiry(ies): {', '.join(sorted(open_inqs))}"
        by_id = {e.arg_id: e for e in rec.entries}
        items = ", ".join(
            f"{_name(eid, names)}:{classify_entry(rg, by_id[eid]).value}"
            for eid in sorted(scope_entries)
        )
        detail = (
            f"RecordGate {_name(gate_id, names)} ({rg.scope.value} {rg.template.value} on "
            f"{_name(rec.id, names)}) is {val.value} [{items or 'empty'}{extra}]"
        )
        return ExplanationTree(gate_id, val, "record_gate", detail)

    if gate_id in graph.composites:
        cg = graph.composites[gate_id]
        children = tuple(
            _explain_single(
                framework,
                graph,
                labels,
                template_values,
                hub_states,
                record_states,
                inp,
                names,
                seen,
                budget_undec,
            )
            for inp in cg.inputs
        )
        detail = (
            f"CompositeGate {_name(gate_id, names)} ({cg.template.value}) is {val.value}"
        )
        return ExplanationTree(gate_id, val, "composite_gate", detail, children)

    hg = graph.hub_gates[gate_id]
    hub = graph.choice_hubs[hg.source_hub]
    hstate = hub_states[hg.source_hub]
    survivors = hstate.survivors
    eliminated = [o for o in hub.options if o not in survivors]
    detail = (
        f"HubGate {_name(gate_id, names)} ({hg.template.value} on {_name(hub.id, names)}) "
        f"is {val.value} (survivors={sorted(survivors)}, eliminated={sorted(eliminated)})"
    )
    return ExplanationTree(gate_id, val, "hub_gate", detail)


def render_text(tree: ExplanationTree, *, indent: int = 0) -> str:
    """Deterministically render an ExplanationTree as readable plain text."""
    pad = "  " * indent
    lines = [f"{pad}- {tree.detail}"]
    for child in tree.children:
        lines.append(render_text(child, indent=indent + 1))
    return "\n".join(lines)
