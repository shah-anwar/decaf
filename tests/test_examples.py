"""Executable versions of the paper figures and worked traces."""

import json

import pytest

from decaf import (
    AttackEdge,
    DeCAF,
    DecafError,
    DependencyTemplate,
    Gate,
    Hub,
    HubTemplate,
    Label,
    MoveError,
    MoveEvent,
    WellFormednessError,
    add_dependency,
    add_gate,
    add_option,
    add_reply,
    add_rival,
    apply_move,
    compute_fork_set,
    conditioning_conditions,
    evaluate,
    evaluate_conditioned,
    evaluate_oracle,
    explain,
    flatten,
    grounded,
    is_conditioning_set,
    is_resolution_template,
    render_text,
    replay,
    validate,
)

IN, OUT, UNDEC = Label.IN, Label.OUT, Label.UNDEC


def choice_hub(framework, hub, *options, epsilon=None):
    for i, option in enumerate(options):
        framework = add_option(
            framework,
            hub,
            option,
            hub_type="action_choice",
            exhaustiveness_id=epsilon if i == 1 else None,
        )
    return framework


def gate(framework, name, target, hub, beta, *, reliance=False, template=HubTemplate.ALL):
    return add_gate(
        framework,
        name,
        target,
        "reliance" if reliance else "attack",
        Gate(name, template, hub, beta),
    )


def select(result, *args):
    return tuple(result.labels[arg] for arg in args)


def test_figure_1_timelines_and_flattening():
    prefix = add_dependency(DeCAF(), "H_C", "d_C", "fact_claim")
    for order in ("A", "B"):
        prefix = add_reply(prefix, order)
        prefix = add_reply(prefix, f"m_{order}", order, reliances=("H_C",))
    timeline_a = add_reply(prefix, "r_1", "d_C")
    timeline_b = add_reply(prefix, "e_loc", "m_B")
    args = ("A", "B", "d_C", "m_A", "m_B")
    assert select(evaluate(prefix), *args) == (OUT, OUT, IN, IN, IN)
    assert select(evaluate(timeline_a), *args, "r_1") == (IN, IN, OUT, OUT, OUT, IN)
    assert select(evaluate(timeline_b), *args, "e_loc") == (OUT, IN, IN, IN, OUT, IN)
    assert flatten(prefix).attacks == {
        ("d_C", "¬d_C"),
        ("¬d_C", "m_A"),
        ("¬d_C", "m_B"),
        ("m_A", "A"),
        ("m_B", "B"),
    }
    for framework in (prefix, timeline_a, timeline_b):
        flat = grounded(flatten(framework))
        assert {arg: flat[arg] for arg in framework.arguments} == evaluate(framework).labels


def test_rival_labs():
    prefix = add_dependency(DeCAF(), "lab", "d_1", "fact_claim")
    for order in ("A", "B"):
        prefix = add_reply(add_reply(prefix, order), f"m_{order}", order, reliances=("lab",))
    prefix = add_reply(prefix, "E")
    assert select(evaluate(prefix), "A", "B", "E") == (OUT, OUT, IN)
    rival = add_rival(prefix, "lab", "d_2", False, exhaustiveness_id="epsilon")
    assert rival.reliances == prefix.reliances
    assert evaluate(rival).emitter_labels["lab"] is UNDEC
    rival = gate(rival, "g", "E", "lab", {"d_1": False, "d_2": True})
    assert select(evaluate(rival), "A", "B", "E", "epsilon") == (UNDEC, UNDEC, UNDEC, IN)
    same = add_rival(prefix, "lab", "d_2", True)
    assert evaluate(same).emitter_labels["lab"] is IN
    assert select(evaluate(same), "A", "B") == (OUT, OUT)
    repeated = add_reply(rival, "repeat", "d_1")
    result = evaluate(repeated)
    assert select(result, "A", "B", "E", "d_1", "d_2") == (IN, IN, OUT, OUT, IN)
    assert result.emitter_labels["lab"] is OUT


def test_figure_2a_warfarin():
    framework = choice_hub(DeCAF(), "H_1", "x_1", "x_2", "x_3", epsilon="epsilon_1")
    framework = add_dependency(framework, "D_1", "d_1", "fact_claim")
    framework = add_dependency(framework, "D_2", "d_2", "fact_claim")
    framework = gate(
        add_reply(framework, "y"),
        "g_bleed",
        "y",
        "H_1",
        {"x_1": "D_1", "x_2": "D_2", "x_3": False},
    )
    assert select(evaluate(framework), "g_bleed", "y") == (UNDEC, UNDEC)
    perforation = add_reply(framework, "a_3", "x_3")
    result = evaluate(perforation)
    assert select(result, "g_bleed", "y", "x_1", "x_2", "x_3") == (IN, OUT, IN, IN, OUT)
    assert tuple(result.display_labels[x] for x in ("x_1", "x_2", "x_3")) == (UNDEC, UNDEC, OUT)
    assert result.hub_states["H_1"].clean == {"x_1", "x_2"}
    cq = evaluate(add_reply(perforation, "reversal", "g_bleed"))
    assert select(cq, "g_bleed", "y", "x_1", "x_2", "d_1", "d_2") == (OUT, IN, IN, IN, IN, IN)
    assert cq.template_values["g_bleed"] is IN
    longer_list = evaluate(add_reply(perforation, "new_option", "epsilon_1"))
    assert select(longer_list, "epsilon_1", "g_bleed", "y") == (OUT, UNDEC, UNDEC)
    assert longer_list.hub_states["H_1"].worlds == {"x_1", "x_2", None}
    refuted = evaluate(add_reply(perforation, "refutation", "d_1"))
    assert select(refuted, "d_1", "x_1", "g_bleed", "y") == (OUT, IN, UNDEC, UNDEC)


def test_figure_2b_hydralazine():
    framework = choice_hub(DeCAF(), "H_2", "z_1", "z_2")
    framework = add_reply(add_reply(add_reply(framework, "y"), "o", "y"), "u", "o")
    assert select(evaluate(framework), "u", "o", "y") == (IN, OUT, IN)
    framework = gate(framework, "g_1", "y", "H_2", {"z_1": True, "z_2": False})
    framework = gate(framework, "g_2", "u", "H_2", {"z_1": False, "z_2": True})
    base = evaluate(framework)
    assert select(base, "g_1", "g_2", "u", "o", "y") == (UNDEC,) * 5
    assert compute_fork_set(framework, base) == {"H_2"}
    result = evaluate_conditioned(framework, trace=True)
    assert result.world_count == 2 and result.labels["y"] is OUT
    assert result.world_traces[1].labels["o"] is IN
    assert result.labels == evaluate_oracle(framework).labels
    broken = add_reply(framework, "broken cuff", "o")
    result = evaluate_conditioned(broken, trace=True)
    assert result.labels["y"] is UNDEC
    assert [run.labels["y"] for run in result.world_traces] == [OUT, IN]
    assert "With z_2, y is IN" in render_text(explain(broken, result, "y"))


def analgesia_framework():
    framework = choice_hub(DeCAF(), "H_3", "p_1", "p_2")
    framework = choice_hub(framework, "H_4", "q_1", "q_2")
    framework = gate(framework, "g_c", "q_2", "H_3", {"p_1": False, "p_2": True})
    framework = gate(add_reply(framework, "y"), "g_3", "y", "H_3", {"p_1": True, "p_2": False})
    return gate(framework, "g_4", "y", "H_4", {"q_1": True, "q_2": False})


def test_figure_3_analgesia_anaesthesia_and_explanation():
    framework = analgesia_framework()
    base = evaluate(framework)
    assert select(base, "g_c", "g_3", "g_4", "y") == (UNDEC,) * 4
    assert compute_fork_set(framework, base) == {"H_3"}
    assert conditioning_conditions(framework, base, {"H_4"}) == (True, False)
    assert is_conditioning_set(framework, base, {"H_4"}) is False
    assert evaluate_conditioned(framework, {"H_4"}).labels["y"] is UNDEC
    result = evaluate_conditioned(framework, trace=True)
    assert result.world_count == 2 and result.labels["y"] is OUT
    assert result.world_traces[1].labels["q_2"] is OUT
    assert result.world_traces[1].hub_states["H_4"].worlds == {"q_1"}
    assert result.labels == evaluate_oracle(framework).labels
    both = evaluate_conditioned(framework, {"H_3", "H_4"}, trace=True)
    assert [tuple(run.choices.values()) for run in both.world_traces] == [
        ("p_1", "q_1"),
        ("p_1", "q_2"),
        ("p_2", "q_1"),
    ]
    tree = explain(framework, result, "y")
    assert tree.reason == "conditioned"
    assert [run.children[0].detail for run in tree.children] == ["p_1", "p_2"]
    assert [run.children[-1].children[0].subject for run in tree.children] == ["g_3", "g_4"]
    terms = {
        "y": "Same-day discharge",
        "p_1": "an opioid",
        "p_2": "an NSAID",
        "q_1": "deep sedation",
        "q_2": "the local block",
        "ε:H_4": "for anaesthesia",
    }
    assert render_text(tree, terms) == (
        "Same-day discharge is OUT across the admissible runs. With an opioid, Same-day "
        "discharge is OUT because the objection g_3 holds (the ALL criterion is IN for H_3 "
        "(an opioid is chosen (its annotated value is IN))). With an NSAID, Same-day "
        "discharge is OUT because the objection g_4 holds (the ALL criterion is IN for H_4 "
        "(deep sedation survives (its annotated value is IN), and the local block is ruled out "
        "(the objection g_c holds (the ALL criterion is IN for H_3 (an NSAID is chosen "
        "(its annotated value is IN)))), and the option list for anaesthesia is IN))."
    )
    assert explain(framework, evaluate_conditioned(framework), "y") == tree


def test_figure_4_backward_trace():
    framework = choice_hub(DeCAF(), "imaging", "CTPA", "VQ", epsilon="eps")
    for dep in ("d_K", "d_P", "d_R", "d_N", "d_A"):
        framework = add_dependency(framework, f"H_{dep}", dep, "fact_claim")
    framework = add_reply(framework, "m", "CTPA", reliances=("H_d_K", "H_d_P"))
    framework = add_reply(framework, "m'", "CTPA", reliances=("H_d_A",))
    framework = add_reply(framework, "a", "VQ", reliances=("H_d_N",))
    framework = add_reply(framework, "r", "a", reliances=("H_d_R",))
    framework = gate(
        add_reply(framework, "y"),
        "g_ct",
        "y",
        "imaging",
        {"CTPA": True, "VQ": False},
        reliance=True,
    )
    result = evaluate(framework)
    assert select(result, "y", "g_ct", "CTPA", "VQ", "a", "m", "m'", "r") == (
        OUT,
        OUT,
        OUT,
        IN,
        OUT,
        IN,
        IN,
        IN,
    )
    tree = explain(framework, result, "y")
    criterion = tree.children[0].children[0].children[0]
    assert (criterion.reason, criterion.detail, criterion.label) == ("criterion", "ALL", OUT)
    (hub,) = criterion.children
    eliminated, survivor = hub.children
    assert (eliminated.subject, survivor.subject) == ("CTPA", "VQ")
    assert eliminated.children[0].children[0].subject == "m"
    assert [
        link.children[0].subject
        for link in eliminated.children[0].children[0].children[0].children
    ] == ["d_K", "d_P"]
    objection = survivor.children[-1].children[0].children[0]
    answer = objection.children[0].children[0]
    assert (objection.subject, answer.subject) == ("a", "r")
    assert answer.children[0].children[0].subject == "d_R"
    terms = {
        "y": "IV pre-hydration",
        "VQ": "V/Q scan",
        "m": "about the contrast contraindication",
        "d_K": "eGFR 25",
        "d_P": "the contrast policy",
        "d_R": "the on-call rota",
        "a": "about overnight V/Q unavailability",
        "r": "from the team that confirmed V/Q",
    }
    text = render_text(tree, terms)
    assert text == (
        "IV pre-hydration is OUT because the required support g_ct fails (the ALL criterion "
        "is OUT for imaging (CTPA is ruled out (the objection about the contrast contraindication "
        "holds (the required support eGFR 25 holds and the required support the contrast policy "
        "holds)), and V/Q scan survives (its annotated value is OUT and the objection about "
        "overnight V/Q unavailability is defeated (the objection from the team that confirmed "
        "V/Q holds (the required support the on-call rota holds)))))."
    )
    assert render_text(explain(framework, result, "y"), terms) == text


def test_remark_4_odd_cycle():
    framework = add_reply(add_reply(add_reply(DeCAF(), "A"), "B", "A"), "C", "B")
    with pytest.raises(MoveError, match="fresh"):
        add_reply(framework, "A", "C")
    odd = DeCAF(framework.arguments, (*framework.attacks, AttackEdge("A", "C")))
    with pytest.raises(WellFormednessError, match="Forest law.*cycle"):
        validate(odd)


def test_state_and_credulous_templates():
    framework = choice_hub(DeCAF(), "H", "x", "z")
    templates = (HubTemplate.SETTLED, HubTemplate.CONTESTED, HubTemplate.PRECAUTIONARY_ANY)
    for template in templates:
        assert not is_resolution_template(template)
        framework = gate(
            add_reply(framework, f"{template}_target"),
            template.value,
            f"{template}_target",
            "H",
            {"x": True, "z": False},
            template=template,
        )
    assert tuple(evaluate(framework).template_values.values()) == (OUT, IN, IN)
    contest = add_reply(framework, "r", "z", mutual=True)
    assert tuple(evaluate(contest).template_values.values()) == (UNDEC, UNDEC, IN)
    settled = add_reply(framework, "r", "z")
    assert tuple(evaluate(settled).template_values.values()) == (IN, OUT, IN)
    assert (
        evaluate_conditioned(framework, {"H"}).template_values
        == evaluate(framework).template_values
    )
    with pytest.raises(DecafError, match="resolution templates"):
        evaluate_oracle(framework)


def test_qsofa_thresholds_and_replies():
    framework = DeCAF()
    for dep in ("BP", "respiration", "mentation", "risk", "weighted"):
        framework = add_dependency(framework, f"H_{dep}", dep, "fact_claim")
    inputs = ("H_BP", "H_respiration", "H_mentation")
    framework = add_gate(
        framework,
        "two",
        "risk",
        "reliance",
        Gate("two", DependencyTemplate.AT_LEAST, dependencies=inputs, threshold=2),
    )
    framework = add_gate(
        framework,
        "sum",
        "weighted",
        "reliance",
        Gate(
            "sum",
            DependencyTemplate.WSUM,
            dependencies=inputs,
            threshold=2.5,
            weights={"H_BP": 1.5, "H_respiration": 1, "H_mentation": 0},
        ),
    )
    framework = add_reply(framework, "screen", "mentation")
    assert select(evaluate(framework), "risk", "weighted") == (IN, IN)
    challenge = add_reply(framework, "cuff", "BP", mutual=True)
    assert select(evaluate(challenge), "risk", "weighted") == (UNDEC, UNDEC)
    assert select(evaluate_conditioned(challenge, {"H_BP"}), "risk", "weighted") == (
        UNDEC,
        UNDEC,
    )
    assert select(evaluate(add_reply(challenge, "repeat", "BP")), "risk", "weighted") == (
        OUT,
        OUT,
    )


def test_weighted_threshold_decimal_boundary():
    framework = add_dependency(add_dependency(DeCAF(), "A", "a", "fact"), "B", "b", "fact")
    framework = add_gate(
        add_reply(framework, "y"),
        "g",
        "y",
        "attack",
        Gate(
            "g",
            DependencyTemplate.WSUM,
            dependencies=("A", "B"),
            threshold=0.8,
            weights={"A": 0.1, "B": 0.7},
        ),
    )
    assert select(evaluate(framework), "g", "y") == (IN, OUT)
    assert evaluate(framework).labels == evaluate_oracle(framework).labels
    challenge = add_reply(framework, "check", "a", mutual=True)
    assert select(evaluate(challenge), "g", "y") == (UNDEC, UNDEC)
    conditioned = evaluate_conditioned(challenge, {"A"}, trace=True)
    assert [run.template_values["g"] for run in conditioned.world_traces] == [IN, OUT]


def test_append_only_json_log_and_exact_prefix_replay():
    events = (
        MoveEvent("reply", "y"),
        MoveEvent(
            "reply",
            "m",
            "y",
            reliances=("D",),
            new_1hubs=(Hub("D", ("d",), "fact_claim", beta={"d": True}),),
        ),
        MoveEvent("dependency", "d2", hub_id="D2", hub_type="fact_claim"),
        MoveEvent("rival", "better", hub_id="D", beta_value=False, exhaustiveness_id="ed"),
        MoveEvent("option", "x", hub_id="H", hub_type="action_choice"),
        MoveEvent("option", "z", hub_id="H", exhaustiveness_id="eh"),
        MoveEvent(
            "gate",
            "g",
            "y",
            edge_kind="attack",
            spec=Gate("g", HubTemplate.ALL, "H", {"x": "D", "z": False}),
        ),
        MoveEvent(
            "gate",
            "sum",
            "y",
            edge_kind="reliance",
            spec=Gate(
                "sum",
                DependencyTemplate.WSUM,
                dependencies=("D2", "D3"),
                threshold=2.5,
                weights={"D2": 1.5, "D3": 1},
            ),
        ),
    )
    events = (
        *events[:-1],
        MoveEvent("dependency", "d3", hub_id="D3", hub_type="fact_claim"),
        events[-1],
    )
    records = json.loads(json.dumps([event.to_dict() for event in events], ensure_ascii=False))
    restored = tuple(MoveEvent.from_dict(record) for record in records)
    assert restored == events
    snapshot = DeCAF()
    for i, event in enumerate(events, 1):
        old = snapshot
        snapshot = apply_move(snapshot, event)
        assert replay(restored, prefix=i) == snapshot
        assert old.arguments < snapshot.arguments
        assert snapshot.attacks[: len(old.attacks)] == old.attacks
        assert snapshot.reliances[: len(old.reliances)] == old.reliances
    assert replay(restored) == snapshot
    assert replay(restored, prefix=0) == DeCAF()
