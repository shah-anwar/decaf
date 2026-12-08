"""Exact parity & tier-escalation tests for 3-tier SCC-aware IncrementalEvaluator (v0.7.0)."""

from __future__ import annotations

import random

import pytest

from decaf import (
    BetaLookup,
    ComparisonPredicate,
    CompositeGate,
    CompositeTemplate,
    HubGate,
    HubTemplate,
    IncrementalEvaluator,
    Label,
    RecordGate,
    RecordScope,
    RecordTemplate,
    evaluate_conditioned,
)


def _assert_parity(inc: IncrementalEvaluator, *, max_worlds: int | None = None) -> None:
    expected = evaluate_conditioned(inc.framework, max_worlds=max_worlds)
    got = inc.result
    assert got.labels == expected.labels
    assert got.display_labels == expected.display_labels
    assert got.template_values == expected.template_values
    assert got.hub_states == expected.hub_states
    assert got.record_states == expected.record_states
    assert got.conditioning_set == expected.conditioning_set
    assert got.budget_exhausted == expected.budget_exhausted
    assert got.budget_undec == expected.budget_undec


def test_incremental_tier1_tier2_tier3_and_sink_resweep():
    inc = IncrementalEvaluator()
    inc.add_record("R", variable="lactate", subject="pt_1")
    _assert_parity(inc)
    inc.open_inquiry("R", "i1", value=4.2, rank=100)
    _assert_parity(inc)
    pred = ComparisonPredicate("value", ">", 3.5)
    inc.add_record_gate(RecordGate("rg1", "R", RecordScope.ACTIVE, RecordTemplate.ALL, pred))
    _assert_parity(inc)

    # Confirm inquiry -> promotes to IN -> rg1 turns IN!
    inc.confirm_inquiry("R", "i1", "c1")
    _assert_parity(inc)
    assert inc.result.labels["rg1"] is Label.IN

    # Supersede with 2.0, then attack 2.0 (Tier 2 dormant-and-revive waking 4.2!).
    inc.add_supersede("R", "s1", "e2", value=2.0, bar_rank=150, entry_rank=200)
    _assert_parity(inc)
    assert inc.result.labels["rg1"] is Label.OUT
    u_wake = inc.add_reply("atk_e2", "e2")
    assert u_wake.tier == 2
    _assert_parity(inc)
    assert inc.result.labels["rg1"] is Label.IN

    # Build Hydralazine diamond on H_2 (Tier 3 conditioning) and test Tier-1 sink-tree resweep!
    inc.add_choice_option("H_2", "z_1")
    inc.add_choice_option("H_2", "z_2")
    inc.add_reply("y")
    inc.add_reply("o", "y")
    inc.add_reply("u", "o")
    inc.add_hub_gate(HubGate("g_1", "H_2", HubTemplate.ALL, {"z_1": True, "z_2": False}), "y")
    u3 = inc.add_hub_gate(HubGate("g_2", "H_2", HubTemplate.ALL, {"z_1": False, "z_2": True}), "u")
    assert u3.tier == 3
    _assert_parity(inc)
    assert inc.result.labels["y"] is Label.OUT

    # Tier-1 local reply inside the conditioned sink tree (broken_cuff -> o)!
    u_sink = inc.add_reply("broken_cuff", "o")
    assert u_sink.tier == 1
    assert u_sink.recomputed_worlds == 2
    _assert_parity(inc)
    assert inc.result.labels["y"] is Label.UNDEC


@pytest.mark.parametrize("max_worlds", [None, 1, 2, 4])
def test_incremental_seeded_random_move_histories(max_worlds: int | None):
    rng = random.Random(9001 + (0 if max_worlds is None else max_worlds))
    for trial in range(30):
        inc = IncrementalEvaluator(max_worlds=max_worlds)
        rid = f"R_{trial}"
        inc.add_record(rid)
        inc.add_entry(rid, "e0", value=rng.choice(["hi", "lo"]), rank=100)
        beta = BetaLookup(on="value", mapping={"hi": True, "lo": False}, on_unknown=Label.UNDEC)
        inc.add_record_gate(
            RecordGate("rg0", rid, RecordScope.ACTIVE, RecordTemplate.ALL, beta, matcher_spec=beta)
        )
        inc.add_record_gate(
            RecordGate(
                "rg1",
                rid,
                RecordScope.HISTORY,
                RecordTemplate.ANY,
                beta,
                require_complete=True,
                matcher_spec=beta,
            )
        )
        inc.add_composite(CompositeGate("cg0", CompositeTemplate.ALL, ("rg0", "rg1")))
        inc.add_choice_option("H0", "o0")
        inc.add_choice_option("H0", "o1")
        inc.add_reply("y")
        inc.add_reply("o", "y")
        inc.add_hub_gate(HubGate("hg0", "H0", HubTemplate.ALL, {"o0": True, "o1": False}), "y")
        inc.add_hub_gate(HubGate("hg1", "H0", HubTemplate.ALL, {"o0": False, "o1": True}), "o")
        _assert_parity(inc, max_worlds=max_worlds)

        for step in range(15):
            move_kind = rng.choice(["reply", "mutual", "supersede", "gap", "inquiry", "option"])
            if move_kind == "reply":
                target = rng.choice(sorted(inc.framework.arguments))
                inc.add_reply(f"r_{step}", target)
            elif move_kind == "mutual":
                candidates = [
                    a
                    for a in sorted(inc.framework.arguments)
                    if a not in {"hg0", "hg1"}
                ]
                inc.add_reply(f"m_{step}", rng.choice(candidates), mutual=True)
            elif move_kind == "supersede":
                rank_base = 200 + step * 50
                inc.add_supersede(
                    rid,
                    f"s_{step}",
                    f"es_{step}",
                    value=rng.choice(["hi", "lo", "unk"]),
                    bar_rank=rank_base - 10,
                    entry_rank=rank_base,
                )
            elif move_kind == "gap":
                inc.add_missing_gap(rid, f"gap_{step}", rank=1000 + step)
            elif move_kind == "inquiry":
                inc.open_inquiry(rid, f"iq_{step}", value=rng.choice(["hi", "lo"]), rank=100)
                if rng.random() < 0.5:
                    inc.confirm_inquiry(rid, f"iq_{step}", f"cf_{step}")
                else:
                    inc.refute_inquiry(rid, f"iq_{step}", f"rf_{step}")
            else:
                oid = f"o_extra_{step}"
                inc.add_choice_option("H0", oid)
                if rng.random() < 0.5:
                    inc.annotate_gate("hg0", oid, rng.choice([True, False]))
            _assert_parity(inc, max_worlds=max_worlds)
