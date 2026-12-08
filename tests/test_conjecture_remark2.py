"""Unconditional Theorem 3 differential probe: 4-cycle Supersede Bars + cliques vs. oracle."""

from __future__ import annotations

import random

import pytest

from decaf import (
    BetaLookup,
    CompositeGate,
    CompositeTemplate,
    DeCAF,
    HubGate,
    HubTemplate,
    Label,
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
    add_supersede,
    evaluate_conditioned,
    evaluate_oracle,
    flatten_with_selectors,
    open_inquiry,
    sceptical_preferred,
)

_RES_HUB_TEMPLATES = (
    HubTemplate.ALL,
    HubTemplate.PRESENCE,
    HubTemplate.ABSENCE,
    HubTemplate.ABSENCE_V,
)


def _random_theorem3_framework(rng: random.Random) -> DeCAF:
    """Generate arbitrary Layer 1 DeCAFs in the Boolean/resolution fragment (NO E caveat!)."""
    fw = DeCAF()
    rid = "R0"
    fw = add_record(fw, rid)
    fw = add_entry(fw, rid, "e0", value=rng.choice(["hi", "lo", "unk"]), rank=100)
    if rng.random() < 0.45:
        fw = add_reply(fw, "atk_e0", "e0", mutual=rng.random() < 0.5)
    if rng.random() < 0.6:
        if rng.random() < 0.4:
            fw = add_entry(fw, rid, "e1", value=rng.choice(["hi", "lo", "unk"]), rank=100)
        else:
            fw = add_supersede(
                fw,
                rid,
                "s1",
                "e1",
                value=rng.choice(["hi", "lo", "unk"]),
                bar_rank=150,
                entry_rank=200,
            )
            if rng.random() < 0.5:
                fw = add_reply(fw, "atk_s1", "s1", mutual=rng.random() < 0.5)
        if rng.random() < 0.45:
            fw = add_reply(fw, "atk_e1", "e1", mutual=rng.random() < 0.5)
    if rng.random() < 0.35:
        # Mid-timeline backfill or newer supersede!
        if rng.random() < 0.5:
            fw = add_supersede(
                fw,
                rid,
                "s_back",
                "e_back",
                value=rng.choice(["hi", "lo"]),
                bar_rank=75,
                entry_rank=50,
            )
        else:
            fw = open_inquiry(fw, rid, "inq0", value=rng.choice(["hi", "lo"]), rank=200)
    if rng.random() < 0.3:
        fw = add_missing_gap(fw, rid, "gap0", rank=175)
        if rng.random() < 0.4:
            fw = add_reply(fw, "atk_gap", "gap0")

    beta = BetaLookup(on="value", mapping={"hi": True, "lo": False}, on_unknown=Label.UNDEC)
    rg_ids: list[str] = []
    for i in range(rng.randint(1, 2)):
        rg_id = f"rg{i}"
        fw = add_record_gate(
            fw,
            RecordGate(
                rg_id,
                rid,
                rng.choice([RecordScope.ACTIVE, RecordScope.HISTORY]),
                rng.choice(list(RecordTemplate)),
                beta,
                require_complete=rng.random() < 0.5,
                matcher_spec=beta,
            ),
        )
        if rng.random() < 0.25:
            fw = add_reply(fw, f"cq_{rg_id}", rg_id, mutual=rng.random() < 0.4)
        rg_ids.append(rg_id)

    exports = list(rg_ids)
    if len(rg_ids) == 2 and rng.random() < 0.5:
        fw = add_composite(
            fw,
            CompositeGate(
                "cg0",
                rng.choice([CompositeTemplate.ALL, CompositeTemplate.ANY, CompositeTemplate.NONE]),
                tuple(rg_ids),
            ),
        )
        exports.append("cg0")

    # ChoiceHub with arbitrary mutual rebuts on options (no E!)
    fw = add_choice_option(fw, "H0", "o0", reliances=(exports[0],) if rng.random() < 0.4 else ())
    fw = add_choice_option(fw, "H0", "o1")
    if rng.random() < 0.4:
        fw = add_reply(fw, "atk_o0", "o0", mutual=rng.random() < 0.5)
    if rng.random() < 0.4:
        fw = add_reply(fw, "atk_o1", "o1", mutual=rng.random() < 0.5)

    fw = add_reply(fw, "y")
    fw = add_reply(fw, "mid", "y")
    b0 = {o: rng.choice([True, False]) for o in ("o0", "o1") if rng.random() < 0.85}
    fw = add_hub_gate(
        fw,
        HubGate("hg0", "H0", rng.choice(_RES_HUB_TEMPLATES), b0),
        "y",
        edge_kind=rng.choice(["attack", "reliance"]),
    )
    if rng.random() < 0.55:
        b1 = {o: rng.choice([True, False]) for o in ("o0", "o1") if rng.random() < 0.85}
        fw = add_hub_gate(
            fw,
            HubGate("hg1", "H0", rng.choice(_RES_HUB_TEMPLATES), b1),
            "mid",
            edge_kind=rng.choice(["attack", "reliance"]),
        )
    if rng.random() < 0.4:
        fw = add_reply(fw, "m_ext", "y", reliances=(rng.choice(exports),))
    return fw


@pytest.mark.parametrize("seed,count", [(3001, 150), pytest.param(3002, 800, marks=pytest.mark.slow)])
def test_unconditional_theorem3_pure_dung_equivalence(seed: int, count: int):
    rng = random.Random(seed)
    for _ in range(count):
        fw = _random_theorem3_framework(rng)
        orc = evaluate_oracle(fw)
        cond = evaluate_conditioned(fw)
        flat = flatten_with_selectors(fw)
        sp = sceptical_preferred(flat.dung)

        # 1. Exact agreement on EVERY original argument (including mutual-rebut neighbours!).
        for arg in fw.arguments:
            assert sp[arg] is orc.labels[arg], f"arg {arg}: dung={sp[arg]} vs oracle={orc.labels[arg]}"
            assert cond.labels[arg] is orc.labels[arg]

        # 2. Exact agreement on ChoiceHub option selection projections sel(opt)!
        for opt, sel_node in flat.option_selectors.items():
            assert sp[sel_node] is orc.selection_labels[opt]
            assert cond.display_labels[opt] is orc.selection_labels[opt]

        # 3. Exact agreement on Record Active selection projections act(entry)!
        for entry_id, act_node in flat.active_selectors.items():
            assert sp[act_node] is orc.selection_labels[entry_id]
            assert cond.display_labels[entry_id] is orc.selection_labels[entry_id]
