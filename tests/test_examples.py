"""Executable worked clinical & engineering traces for DeCAF v0.7.0."""

from __future__ import annotations

from fractions import Fraction

import pytest

from decaf import (
    AndPredicate,
    BetaLookup,
    ComparisonPredicate,
    CompositeGate,
    CompositeTemplate,
    DeCAF,
    EntryMetadata,
    HubGate,
    HubTemplate,
    InquiryMetadata,
    Label,
    MoveError,
    RecordGate,
    RecordScope,
    RecordTemplate,
    add_choice_option,
    add_composite,
    add_entry,
    add_hub_gate,
    add_missing_gap,
    add_record,
    add_record_gate,
    add_reply,
    add_requirement_slot,
    add_supersede,
    compute_fork_set,
    conditioning_conditions,
    confirm_inquiry,
    evaluate,
    evaluate_conditioned,
    evaluate_oracle,
    explain,
    flatten,
    grounded,
    is_conditioning_set,
    open_inquiry,
    refute_inquiry,
    render_text,
    satisfy_slot,
)

IN, OUT, UNDEC = Label.IN, Label.OUT, Label.UNDEC


def select(result, *args):
    return tuple(result.labels[a] for a in args)


def test_two_timeline_shared_record_and_purpose_typed_gates():
    fw = add_record(DeCAF(), "rec_egfr", variable="egfr", subject="pt_1")
    fw = add_entry(fw, "rec_egfr", "e_1", value=18, rank=100)
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_renal_fail",
            "rec_egfr",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", "<", 30),
            purpose="contrast_and_drug_x_safety",
        ),
    )
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_metformin",
            "rec_egfr",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", "<", 45),
            purpose="metformin_hold",
        ),
    )
    for order in ("A", "B"):
        fw = add_reply(fw, order)
        fw = add_reply(fw, f"m_{order}", order, reliances=("rg_renal_fail",))

    assert select(evaluate(fw), "A", "B", "rg_renal_fail", "m_A", "m_B") == (
        OUT,
        OUT,
        IN,
        IN,
        IN,
    )

    # Timeline A: wrong patient lab -> e_1 OUT -> both A and B reinstate!
    timeline_a = add_reply(fw, "r_wrong_pt", "e_1")
    assert select(evaluate(timeline_a), "A", "B", "rg_renal_fail", "rg_metformin") == (
        IN,
        IN,
        OUT,
        OUT,
    )

    # Timeline B: local non-contrast exception on m_B -> only B reinstates; A stays OUT.
    timeline_b = add_reply(fw, "e_loc", "m_B")
    assert select(evaluate(timeline_b), "A", "B", "rg_renal_fail") == (OUT, IN, IN)

    # Purpose-typed gate attack: attacking rg_renal_fail does NOT touch rg_metformin!
    gate_cq = add_reply(fw, "cq_cutoff", "rg_renal_fail")
    assert select(evaluate(gate_cq), "rg_renal_fail", "rg_metformin", "A", "B") == (
        OUT,
        IN,
        IN,
        IN,
    )

    # Pure-Dung flattening matches grounded exactly on all timelines.
    for variant in (fw, timeline_a, timeline_b, gate_cq):
        flat = grounded(flatten(variant))
        ev = evaluate(variant)
        assert {a: flat[a] for a in variant.arguments} == dict(ev.labels)


def test_kcl_hemolysis_backfill_egfr_drop_and_spironolactone():
    # Step 1: Records + Inquiries
    fw = add_record(DeCAF(), "rec_k", variable="serum_potassium", subject="pt_1")
    fw = add_record(fw, "rec_egfr", variable="egfr", subject="pt_1")
    fw = add_record(fw, "rec_spiro", variable="active_med_spironolactone", subject="pt_1")

    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_k_low",
            "rec_k",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", "<", 3.5),
            purpose="hypokalemia_trigger",
        ),
    )
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_k_high",
            "rec_k",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", ">=", 6.0),
            purpose="hyperkalemia_alert",
        ),
    )

    # Step 2: Naive Agent 1 logs 3.8 -> 3.1 -> 6.4 (hemolyzed!)
    fw = add_entry(fw, "rec_k", "e_k1", value=3.8, rank=50)
    fw = add_supersede(fw, "rec_k", "s_k1", "e_k2", value=3.1, bar_rank=75, entry_rank=100)
    fw = add_supersede(
        fw,
        "rec_k",
        "s_k2",
        "e_k3",
        value=6.4,
        bar_rank=125,
        entry_rank=150,
        metadata=EntryMetadata(source_kind="venous_lab", source_ref="lab#8821"),
    )
    assert select(evaluate(fw), "rg_k_low", "rg_k_high") == (OUT, IN)

    # Agent 2 catches hemolyzed 6.4 in ONE move -> s_k2 goes dormant -> 3.1 wakes up!
    fw = add_reply(fw, "atk_hemolyzed", "e_k3")
    ev2 = evaluate(fw)
    assert select(ev2, "rg_k_low", "rg_k_high") == (IN, OUT)
    assert ev2.record_states["rec_k"].active_clean == frozenset({"e_k2"})

    # Step 3: Outdated eGFR 75 -> Today 22 (History+Active drop composite!) + unsolicited spiro
    fw = add_entry(fw, "rec_egfr", "e_egfr_now", value=22, rank=100)
    # In-place historical backfill of 75 BEFORE 22!
    fw = add_supersede(
        fw, "rec_egfr", "s_egfr", "e_egfr_old", value=75, bar_rank=75, entry_rank=50
    )
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_egfr_was_normal",
            "rec_egfr",
            RecordScope.HISTORY,
            RecordTemplate.ANY,
            ComparisonPredicate("value", ">=", 60),
        ),
    )
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_severe_renal",
            "rec_egfr",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", "<", 30),
        ),
    )
    fw = add_composite(
        fw,
        CompositeGate(
            "cg_egfr_drop",
            CompositeTemplate.ALL,
            ("rg_egfr_was_normal", "rg_severe_renal"),
            purpose="acute_egfr_drop",
        ),
    )
    fw = add_entry(
        fw,
        "rec_spiro",
        "e_spiro",
        value=True,
        rank=100,
        metadata=EntryMetadata(source_kind="ehr_mar", source_ref="med#441"),
    )
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_on_spiro",
            "rec_spiro",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", "==", True),
        ),
    )

    # Choice Hub prevents duplicate FHIR orders via SETTLED execution gate.
    for opt in ("opt_std_kcl", "opt_low_dose", "opt_withhold_flag"):
        fw = add_choice_option(fw, "H_kcl", opt)
    fw = add_reply(fw, "m_renal_std", "opt_std_kcl", reliances=("cg_egfr_drop",))
    fw = add_reply(fw, "m_spiro_std", "opt_std_kcl", reliances=("rg_on_spiro",))
    fw = add_reply(fw, "auto_fhir_post")
    fw = add_hub_gate(
        fw,
        HubGate("hg_settled", "H_kcl", HubTemplate.SETTLED),
        "auto_fhir_post",
        edge_kind="reliance",
    )

    # While both opt_low_dose and opt_withhold_flag survive: CONTESTED -> auto_fhir_post OUT!
    ev3 = evaluate(fw)
    assert select(ev3, "cg_egfr_drop", "opt_std_kcl", "hg_settled", "auto_fhir_post") == (
        IN,
        OUT,
        OUT,
        OUT,
    )
    # Protocol defeats low-dose when severe renal + spironolactone -> withhold settles cleanly!
    fw = add_composite(
        fw, CompositeGate("cg_double_risk", CompositeTemplate.ALL, ("cg_egfr_drop", "rg_on_spiro"))
    )
    fw = add_reply(fw, "m_contra_low", "opt_low_dose", reliances=("cg_double_risk",))
    ev4 = evaluate(fw)
    assert select(ev4, "opt_std_kcl", "opt_low_dose", "opt_withhold_flag", "auto_fhir_post") == (
        OUT,
        OUT,
        IN,
        IN,
    )
    assert "OUT" in render_text(explain(fw, ev4, "opt_std_kcl"))


def test_warfarin_pure_boolean_hub_gates_external_and_attackable():
    fw = DeCAF()
    for opt in ("x_open", "x_lap", "x_abx"):
        fw = add_choice_option(fw, "H_proc", opt)
    fw = add_record(fw, "rec_open_bleed", variable="open_bleed_risk", subject="pt_1")
    fw = add_entry(fw, "rec_open_bleed", "e_ob", value=True)
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_open_bleed",
            "rec_open_bleed",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", "==", True),
        ),
    )
    fw = add_record(fw, "rec_lap_bleed", variable="lap_bleed_risk", subject="pt_1")
    fw = add_entry(fw, "rec_lap_bleed", "e_lb", value=True)
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_lap_bleed",
            "rec_lap_bleed",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", "==", True),
        ),
    )
    fw = add_reply(fw, "y_warfarin")
    fw = add_reply(fw, "m_open", "y_warfarin", reliances=("rg_open_bleed",))
    fw = add_reply(fw, "m_lap", "y_warfarin", reliances=("rg_lap_bleed",))
    fw = add_hub_gate(
        fw,
        HubGate("g_open", "H_proc", HubTemplate.ALL, {"x_open": True, "x_lap": False, "x_abx": False}),
        "m_open",
        edge_kind="reliance",
    )
    fw = add_hub_gate(
        fw,
        HubGate("g_lap", "H_proc", HubTemplate.ALL, {"x_open": False, "x_lap": True, "x_abx": False}),
        "m_lap",
        edge_kind="reliance",
    )

    # While antibiotics survive, y_warfarin is UNDEC.
    assert evaluate_conditioned(fw).labels["y_warfarin"] is UNDEC

    # Perforation defeats antibiotics -> both surviving surgical options stop warfarin -> y OUT!
    perf = add_reply(fw, "a_perf", "x_abx")
    res = evaluate_conditioned(perf, trace=True)
    assert res.labels["y_warfarin"] is OUT
    assert res.labels == evaluate_oracle(perf).labels

    # Upgrade over v0.6.0: attack ONLY m_lap (bridging protocol) without touching m_open!
    bridged = add_reply(perf, "bridge_lap", "m_lap")
    assert evaluate_conditioned(bridged).labels["y_warfarin"] is UNDEC

    # Open alternative modelled WITHOUT exhaustiveness E: Inquiry + option relying on it!
    alt = add_record(perf, "rec_alt_proc", variable="alt_proc", subject="pt_1")
    alt = open_inquiry(alt, "rec_alt_proc", "i_alt")
    alt = add_record_gate(
        alt, RecordGate("rg_alt", "rec_alt_proc", RecordScope.ACTIVE, RecordTemplate.PRESENCE)
    )
    alt = add_choice_option(alt, "H_proc", "x_alt", reliances=("rg_alt",), template_refs={"p": "i_alt"})
    assert evaluate_conditioned(alt).labels["y_warfarin"] is UNDEC


def test_hydralazine_and_analgesia_conditioning():
    # Hydralazine: single ChoiceHub H_2 reconverging at two depths of one tree.
    fw = add_choice_option(add_choice_option(DeCAF(), "H_2", "z_1"), "H_2", "z_2")
    fw = add_reply(add_reply(add_reply(fw, "y"), "o", "y"), "u", "o")
    fw = add_hub_gate(fw, HubGate("g_1", "H_2", HubTemplate.ALL, {"z_1": True, "z_2": False}), "y")
    fw = add_hub_gate(fw, HubGate("g_2", "H_2", HubTemplate.ALL, {"z_1": False, "z_2": True}), "u")

    base = evaluate(fw)
    assert base.labels["y"] is UNDEC
    assert compute_fork_set(fw, base) == frozenset({"H_2"})
    cond = evaluate_conditioned(fw, trace=True)
    assert cond.world_count == 2 and cond.labels["y"] is OUT
    assert cond.labels == evaluate_oracle(fw).labels
    broken = add_reply(fw, "broken_cuff", "o")
    res_b = evaluate_conditioned(broken, trace=True)
    assert res_b.labels["y"] is UNDEC
    assert "H_2=z_2" in render_text(explain(broken, res_b, "y"))

    # Analgesia (H_3) + Anaesthesia (H_4): {H_3} valid, {H_4} fails Def. 10(b).
    an = add_choice_option(add_choice_option(DeCAF(), "H_3", "p_1"), "H_3", "p_2")
    an = add_choice_option(add_choice_option(an, "H_4", "q_1"), "H_4", "q_2")
    an = add_reply(an, "y_disch")
    an = add_hub_gate(an, HubGate("g_c", "H_3", HubTemplate.ALL, {"p_1": False, "p_2": True}), "q_2")
    an = add_hub_gate(an, HubGate("g_3", "H_3", HubTemplate.ALL, {"p_1": True, "p_2": False}), "y_disch")
    an = add_hub_gate(an, HubGate("g_4", "H_4", HubTemplate.ALL, {"q_1": True, "q_2": False}), "y_disch")
    an_base = evaluate(an)
    assert is_conditioning_set(an, an_base, {"H_3"})
    assert conditioning_conditions(an, an_base, {"H_4"}) == (True, False)
    assert evaluate_conditioned(an, {"H_3"}).labels["y_disch"] is OUT
    assert evaluate_conditioned(an, {"H_4"}).labels["y_disch"] is UNDEC


def test_blood_glucose_missing_gap_isolation():
    fw = add_record(DeCAF(), "rec_bg", variable="blood_glucose", subject="pt_1")
    fw = add_entry(fw, "rec_bg", "e_1", value=110, rank=100)
    fw = add_missing_gap(fw, "rec_bg", "m_gap", rank=200)
    fw = add_supersede(fw, "rec_bg", "s_1", "e_2", value=140, bar_rank=250, entry_rank=300)

    pred = ComparisonPredicate("value", "<", 180)
    fw = add_record_gate(fw, RecordGate("rg_act", "rec_bg", RecordScope.ACTIVE, RecordTemplate.ALL, pred))
    fw = add_record_gate(
        fw, RecordGate("rg_hist_tol", "rec_bg", RecordScope.HISTORY, RecordTemplate.ALL, pred, require_complete=False)
    )
    fw = add_record_gate(
        fw, RecordGate("rg_hist_strict", "rec_bg", RecordScope.HISTORY, RecordTemplate.ALL, pred, require_complete=True)
    )

    # Active and gap-tolerant History stay IN; strict History pauses at UNDEC!
    assert select(evaluate(fw), "rg_act", "rg_hist_tol", "rg_hist_strict") == (IN, IN, UNDEC)
    assert evaluate(fw).labels == evaluate_oracle(fw).labels

    # Attack MISSING as irrelevant -> strict History flips to IN!
    irrel = add_reply(fw, "atk_irrelevant", "m_gap")
    assert select(evaluate(irrel), "rg_act", "rg_hist_tol", "rg_hist_strict") == (IN, IN, IN)

    # Fill MISSING with out-of-range 210 + defeat gap -> strict History flips to OUT while Active stays IN!
    filled = add_entry(irrel, "rec_bg", "e_gap_val", value=210, rank=Fraction(200))
    assert select(evaluate(filled), "rg_act", "rg_hist_tol", "rg_hist_strict") == (IN, OUT, OUT)


def test_surgery_requirement_slot_and_oncology_inquiry():
    # RequirementSlot cleanly replaces an OUT gate without cloning surgery_x!
    fw = add_record(DeCAF(), "rec_sed", variable="sedation_status", subject="pt_1")
    fw = add_entry(fw, "rec_sed", "e_sed", value="cleared")
    beta1 = BetaLookup(on="value", mapping={"cleared": False}, on_unknown=UNDEC)  # buggy beta!
    fw = add_record_gate(
        fw,
        RecordGate("g_sed_1", "rec_sed", RecordScope.ACTIVE, RecordTemplate.ALL, beta1, matcher_spec=beta1),
    )
    fw = add_reply(fw, "surgery_x")
    fw, _slot = add_requirement_slot(fw, "surgery_x", "sedation", expected_type="sedation_clearance")
    fw = satisfy_slot(fw, "surgery_x", "sedation", "d_1", via="g_sed_1")
    assert evaluate(fw).labels["surgery_x"] is OUT

    # OUT g_sed_1 and plug in corrected g_sed_2 -> surgery_x revives to IN!
    fw = add_reply(fw, "atk_bad_beta", "g_sed_1")
    beta2 = BetaLookup(on="value", mapping={"cleared": True}, on_unknown=UNDEC)
    fw = add_record_gate(
        fw,
        RecordGate("g_sed_2", "rec_sed", RecordScope.ACTIVE, RecordTemplate.ALL, beta2, matcher_spec=beta2),
    )
    fw = satisfy_slot(fw, "surgery_x", "sedation", "d_2", via="g_sed_2")
    assert select(evaluate(fw), "g_sed_1", "d_1", "g_sed_2", "d_2", "surgery_x") == (
        OUT,
        OUT,
        IN,
        IN,
        IN,
    )

    # Oncology Inquiry confirm / refute lifecycle + metadata predicate
    onc = add_record(DeCAF(), "rec_reg", variable="chemo_regimen", subject="pt_1")
    onc = open_inquiry(
        onc,
        "rec_reg",
        "i_reg",
        metadata=InquiryMetadata(target="oncology_agent", author="coord", timestamp=1),
    )
    pred = AndPredicate(
        (
            ComparisonPredicate("value", "==", "FOLFOX"),
            ComparisonPredicate("source_kind", "!=", "llm_claim"),
        )
    )
    onc = add_record_gate(onc, RecordGate("rg_folfox", "rec_reg", RecordScope.ACTIVE, RecordTemplate.ALL, pred))
    assert evaluate(onc).labels["rg_folfox"] is UNDEC

    confirmed = confirm_inquiry(
        onc,
        "rec_reg",
        "i_reg",
        "c_onc",
        value="FOLFOX",
        metadata=EntryMetadata(source_kind="verified_bank", author="oncology_agent"),
    )
    assert evaluate(confirmed).labels["rg_folfox"] is IN

    refuted = refute_inquiry(onc, "rec_reg", "i_reg", "r_onc")
    assert evaluate(refuted).labels["rg_folfox"] is OUT


def test_excluded_odd_3_cycle_rejected():
    fw = add_reply(add_reply(add_reply(DeCAF(), "A"), "B", "A"), "C", "B")
    with pytest.raises(MoveError):
        add_reply(fw, "A", "C")
