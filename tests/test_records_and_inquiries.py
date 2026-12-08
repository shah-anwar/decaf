"""Deep tests for Records, Inquiries, Supersede Bars, MISSING, beta rules, and Layer 2 Builder."""

from __future__ import annotations

import random

import pytest

from decaf import (
    BetaLookup,
    ComparisonPredicate,
    DeCAF,
    HubGate,
    HubTemplate,
    InquiryMetadata,
    Label,
    MoveError,
    RecordGate,
    RecordScope,
    RecordTemplate,
    add_choice_option,
    add_entry,
    add_hub_gate,
    add_record,
    add_record_gate,
    add_reply,
    add_supersede,
    annotate_gate,
    apply_batch,
    archived_inquiries,
    confirm_inquiry,
    evaluate,
    evaluate_conditioned,
    get_or_create_record,
    open_inquiries,
    open_inquiry,
    refute_inquiry,
    search_gates,
    search_records,
)

IN, OUT, UNDEC = Label.IN, Label.OUT, Label.UNDEC


def test_inquiry_confirm_refute_reopen_and_boards():
    fw = add_record(DeCAF(), "rec_lac", variable="serum_lactate", subject="pt_1")
    fw = open_inquiry(
        fw,
        "rec_lac",
        "i_1",
        value=4.2,
        metadata=InquiryMetadata(target="lab_agent", author="triage", timestamp=10),
    )
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_high",
            "rec_lac",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", ">", 3.5),
        ),
    )
    assert len(open_inquiries(fw, target="lab_agent")) == 1
    assert len(open_inquiries(fw, target="other_agent")) == 0
    assert len(archived_inquiries(fw)) == 0
    assert evaluate(fw).labels["rg_high"] is UNDEC

    # Refute -> archived (hidden from open boards), rg_high turns OUT (empty record).
    ref = refute_inquiry(fw, "rec_lac", "i_1", "ref_1")
    assert len(open_inquiries(ref, target="lab_agent")) == 0
    assert len(archived_inquiries(ref)) == 1
    assert evaluate(ref).labels["rg_high"] is OUT

    # Attack the refutation -> reopens i_1 back to UNDEC on open board!
    reopened = add_reply(ref, "atk_ref_1", "ref_1")
    assert len(open_inquiries(reopened, target="lab_agent")) == 1
    assert evaluate(reopened).labels["rg_high"] is UNDEC

    # Confirm -> promotes to IN Entry, clears open board!
    conf = confirm_inquiry(reopened, "rec_lac", "i_1", "conf_1")
    assert len(open_inquiries(conf)) == 0
    assert evaluate(conf).labels["rg_high"] is IN


def test_superseding_inquiry_lifecycle():
    fw = add_record(DeCAF(), "rec_lac", variable="serum_lactate", subject="pt_1")
    fw = add_entry(fw, "rec_lac", "e_old", value=2.0, rank=100)
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_high",
            "rec_lac",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", ">", 3.5),
        ),
    )
    assert evaluate(fw).labels["rg_high"] is OUT

    # Open Superseding Inquiry (pending bar + pending entry 4.5) -> pauses rg_high to UNDEC!
    sup_inq = open_inquiry(
        fw,
        "rec_lac",
        "i_new",
        value=4.5,
        supersede_bar_id="s_new",
        bar_rank=150,
        rank=200,
    )
    assert evaluate(sup_inq).labels["rg_high"] is UNDEC

    # Refute -> clean rollback back to e_old (OUT)!
    rolled_back = refute_inquiry(sup_inq, "rec_lac", "i_new", "ref_new")
    assert evaluate(rolled_back).labels["rg_high"] is OUT

    # Confirm -> supersedes e_old, rg_high flips to IN!
    confirmed = confirm_inquiry(sup_inq, "rec_lac", "i_new", "conf_new")
    assert evaluate(confirmed).labels["rg_high"] is IN

    # Attack supersede bar -> merges e_old (2.0) and i_new (4.5) into peers -> UNDEC!
    merged = add_reply(confirmed, "atk_bar", "s_new")
    assert evaluate(merged).labels["rg_high"] is UNDEC


def test_supersede_dormant_revive_and_mid_timeline_backfill():
    fw = add_record(DeCAF(), "rec_k", variable="potassium", subject="pt_1")
    fw = add_entry(fw, "rec_k", "e_t1", value=3.8, rank=100)
    fw = add_supersede(fw, "rec_k", "s_1", "e_t3", value=6.4, bar_rank=250, entry_rank=300)
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_low",
            "rec_k",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            ComparisonPredicate("value", "<", 3.5),
        ),
    )
    assert evaluate(fw).labels["rg_low"] is OUT

    # Mid-timeline in-place backfill: insert e_t2=3.1 at rank 200 with bar s_mid at 150!
    fw = add_supersede(fw, "rec_k", "s_mid", "e_t2", value=3.1, bar_rank=150, entry_rank=200)
    # e_t3 (6.4) still wins Active.
    assert evaluate(fw).record_states["rec_k"].active_clean == frozenset({"e_t3"})

    # Defeat e_t3 -> s_1 goes dormant -> e_t2 (3.1) wakes up (while s_mid keeps e_t1 suppressed)!
    fw = add_reply(fw, "atk_t3", "e_t3")
    ev = evaluate(fw)
    assert ev.record_states["rec_k"].active_clean == frozenset({"e_t2"})
    assert ev.labels["rg_low"] is IN

    # New peer joins at rank 300 (above dormant s_1) -> s_1 revives automatically!
    fw = add_entry(fw, "rec_k", "e_t3_peer", value=4.1, rank=300)
    ev2 = evaluate(fw)
    assert ev2.record_states["rec_k"].active_clean == frozenset({"e_t3_peer"})
    assert ev2.labels["rg_low"] is OUT


def test_annotate_gate_strict_blank_only_policy():
    fw = add_record(DeCAF(), "rec_alg", variable="allergy", subject="pt_1")
    fw = add_entry(fw, "rec_alg", "e_1", value="stevens_johnson")
    beta_undec = BetaLookup(on="value", mapping={"mild_rash": False}, on_unknown=UNDEC)
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_sev",
            "rec_alg",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            beta_undec,
            matcher_spec=beta_undec,
        ),
    )
    assert evaluate(fw).labels["rg_sev"] is UNDEC

    # Filling blank UNDEC key succeeds and refines UNDEC -> IN!
    fw = annotate_gate(fw, "rg_sev", "stevens_johnson", True)
    assert evaluate(fw).labels["rg_sev"] is IN

    # Overwriting existing key MUST fail!
    with pytest.raises(MoveError):
        annotate_gate(fw, "rg_sev", "stevens_johnson", False)

    # BetaLookup with on_unknown=OUT MUST reject annotate_gate (already decided!).
    beta_closed = BetaLookup(on="value", mapping={"anaphylaxis": True}, on_unknown=OUT)
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg_closed",
            "rec_alg",
            RecordScope.ACTIVE,
            RecordTemplate.ALL,
            beta_closed,
            matcher_spec=beta_closed,
        ),
    )
    with pytest.raises(MoveError):
        annotate_gate(fw, "rg_closed", "stevens_johnson", True)

    # HubGate annotate_gate: blank allowed, overwrite rejected!
    fw = add_choice_option(add_choice_option(fw, "H", "o1"), "H", "o2")
    fw = add_reply(fw, "y")
    fw = add_hub_gate(fw, HubGate("hg", "H", HubTemplate.ALL, {"o1": True}), "y")
    fw = annotate_gate(fw, "hg", "o2", False)
    with pytest.raises(MoveError):
        annotate_gate(fw, "hg", "o2", True)


def test_left_side_prepopulation_mrn_guardrail_and_atomic_batch():
    # Pre-populating unreferenced Records on the left is valid & deterministic.
    fw, rid = get_or_create_record(DeCAF(), "serum_lactate", "pt_1", session_subject="pt_1")
    assert len(search_records(fw, subject="pt_1")) == 1
    assert evaluate(fw).record_states[rid].active_survivors == frozenset()

    # Cross-patient MRN guardrail rejects accidental wrong patient subject!
    with pytest.raises(MoveError, match="MRN/subject guardrail"):
        get_or_create_record(fw, "serum_lactate", "pt_WRONG", session_subject="pt_1")

    # Shared domain subject ("hospital") is allowed inside a patient session.
    fw, _ = get_or_create_record(fw, "kcl_protocol", "hospital", session_subject="pt_1")

    # Atomic $ref batch with auto_inquiry & search_gates
    fw2, refs = apply_batch(
        fw,
        [
            {
                "op": "get_or_create_record",
                "as": "r_k",
                "variable": "serum_potassium",
                "subject": "pt_1",
                "auto_inquiry": True,
            },
            {
                "op": "record_gate",
                "as": "g_k",
                "gate_id": "rg_k_low",
                "record_id": "$ref:r_k",
                "matcher": ComparisonPredicate("value", "<", 3.5),
                "purpose": "hypokalemia",
            },
            {"op": "reply", "as": "ord", "arg_id": "order_kcl"},
            {"op": "requirement_slot", "target_id": "$ref:ord", "slot_name": "k_low"},
            {
                "op": "satisfy_slot",
                "target_id": "$ref:ord",
                "slot_name": "k_low",
                "satisfier_id": "d_k",
                "via": "$ref:g_k",
            },
        ],
        session_subject="pt_1",
    )
    assert refs["g_k"] == "rg_k_low"
    assert len(search_gates(fw2, query="hypo")) == 1
    assert evaluate(fw2).labels["order_kcl"] is UNDEC

    # Fail-fast "Did you mean?" suggestion + atomic rollback (fw2 unchanged on error!)
    with pytest.raises(MoveError, match="Did you mean: 'rg_k_low'"):
        apply_batch(
            fw2,
            [
                {"op": "reply", "arg_id": "temp_arg"},
                {"op": "reply", "arg_id": "bad_rel", "reliances": ["rg_k_lo"]},
            ],
        )
    assert "temp_arg" not in fw2.arguments


def _random_inquiry_graph(rng: random.Random) -> tuple[DeCAF, str, str]:
    fw = add_record(DeCAF(), "R1")
    n_entries = rng.randint(1, 3)
    for i in range(n_entries):
        fw = add_entry(fw, "R1", f"e{i}", value=rng.choice([1, 5]), rank=(i + 1) * 100)
        if i > 0 and rng.random() < 0.6:
            fw = add_supersede(
                fw, "R1", f"s{i}", f"es{i}", value=rng.choice([1, 5]), bar_rank=i * 100 + 50, entry_rank=i * 100 + 80
            )
    if rng.random() < 0.5:
        fw = open_inquiry(fw, "R1", "inq", value=rng.choice([1, 5]), rank=500)
    else:
        fw = open_inquiry(
            fw, "R1", "inq", value=rng.choice([1, 5]), supersede_bar_id="s_inq", bar_rank=450, rank=500
        )
    pred = ComparisonPredicate("value", ">", 3)
    fw = add_record_gate(
        fw,
        RecordGate(
            "rg1",
            "R1",
            rng.choice([RecordScope.ACTIVE, RecordScope.HISTORY]),
            rng.choice(list(RecordTemplate)),
            pred,
        ),
    )
    fw = add_choice_option(add_choice_option(fw, "H1", "o1"), "H1", "o2")
    fw = add_reply(fw, "m1", "o1", reliances=("rg1",))
    fw = add_reply(fw, "y")
    fw = add_hub_gate(
        fw,
        HubGate("hg1", "H1", HubTemplate.ALL, {"o1": rng.choice([True, False]), "o2": rng.choice([True, False])}),
        "y",
    )
    return fw, "R1", "inq"


@pytest.mark.parametrize("seed,count", [(7001, 200), pytest.param(7002, 1000, marks=pytest.mark.slow)])
def test_inquiry_resolution_refines_fuzz(seed: int, count: int):
    rng = random.Random(seed)
    for _ in range(count):
        fw, rid, inq = _random_inquiry_graph(rng)
        before = evaluate_conditioned(fw)
        for after in (
            confirm_inquiry(fw, rid, inq, "conf"),
            refute_inquiry(fw, rid, inq, "ref"),
        ):
            res_after = evaluate_conditioned(after)
            for arg, lbl_before in before.labels.items():
                assert res_after.labels[arg].refines(lbl_before)
