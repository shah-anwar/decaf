"""Theorem 2 differential verification: soundness, monotonicity, K_fork, and K_min exactness."""

from __future__ import annotations

import random

import pytest

from decaf import (
    BetaLookup,
    ComparisonPredicate,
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
    compute_fork_set,
    compute_min_conditioning_set,
    evaluate,
    evaluate_conditioned,
    evaluate_oracle,
    is_conditioning_set,
    is_read_once,
    open_inquiry,
)

_RES_HUB_TEMPLATES = (
    HubTemplate.ALL,
    HubTemplate.PRESENCE,
    HubTemplate.ABSENCE,
    HubTemplate.ABSENCE_V,
)


def _random_v070_framework(rng: random.Random, *, reconvergent: bool = True) -> DeCAF:
    fw = DeCAF()
    # 1. Records with entries, supersede bars, inquiries, and MISSING gaps.
    n_recs = rng.randint(1, 2)
    rg_ids: list[str] = []
    for r in range(n_recs):
        rid = f"R{r}"
        fw = add_record(fw, rid)
        e0 = f"r{r}_e0"
        fw = add_entry(fw, rid, e0, value=rng.choice(["lo", "hi", "unk"]), rank=100)
        if rng.random() < 0.35:
            fw = add_reply(fw, f"atk_{e0}", e0, mutual=rng.random() < 0.5)
        if rng.random() < 0.5:
            e1 = f"r{r}_e1"
            if rng.random() < 0.5:
                fw = add_entry(fw, rid, e1, value=rng.choice(["lo", "hi", "unk"]), rank=100)
            else:
                bar = f"r{r}_s1"
                fw = add_supersede(
                    fw, rid, bar, e1, value=rng.choice(["lo", "hi", "unk"]), bar_rank=150, entry_rank=200
                )
                if rng.random() < 0.45:
                    fw = add_reply(fw, f"atk_{bar}", bar, mutual=rng.random() < 0.5)
            if rng.random() < 0.4:
                fw = add_reply(fw, f"atk_{e1}", e1, mutual=rng.random() < 0.5)
        if rng.random() < 0.35:
            fw = open_inquiry(fw, rid, f"r{r}_inq", value=rng.choice(["lo", "hi"]), rank=200)
        if rng.random() < 0.3:
            fw = add_missing_gap(fw, rid, f"r{r}_gap", rank=175)
            if rng.random() < 0.4:
                fw = add_reply(fw, f"atk_gap_{r}", f"r{r}_gap")

        n_gates = rng.randint(1, 2) if reconvergent else 1
        for g in range(n_gates):
            rg_id = f"rg{r}_{g}"
            scope = rng.choice([RecordScope.ACTIVE, RecordScope.HISTORY])
            tmpl = rng.choice(list(RecordTemplate))
            beta = BetaLookup(
                on="value",
                mapping={"hi": True, "lo": False},
                on_unknown=Label.UNDEC,
            )
            fw = add_record_gate(
                fw,
                RecordGate(
                    rg_id,
                    rid,
                    scope,
                    tmpl,
                    beta,
                    require_complete=rng.random() < 0.5,
                    matcher_spec=beta,
                ),
            )
            if rng.random() < 0.25:
                fw = add_reply(fw, f"cq_{rg_id}", rg_id, mutual=rng.random() < 0.4)
            rg_ids.append(rg_id)

    # 2. Optional CompositeGate (including AT_LEAST and WSUM).
    export_gates = list(rg_ids)
    if len(rg_ids) >= 2 and rng.random() < 0.65:
        inps = tuple(rng.sample(rg_ids, k=min(len(rg_ids), rng.randint(2, 3))))
        ctmpl = rng.choice(list(CompositeTemplate))
        if ctmpl is CompositeTemplate.AT_LEAST:
            cg = CompositeGate("cg0", ctmpl, inps, threshold=rng.randint(1, len(inps)))
        elif ctmpl is CompositeTemplate.WSUM:
            w = {inp: rng.randint(1, 3) for inp in inps}
            cg = CompositeGate("cg0", ctmpl, inps, weights=w, threshold=rng.randint(1, sum(w.values())))
        else:
            cg = CompositeGate("cg0", ctmpl, inps)
        fw = add_composite(fw, cg)
        if rng.random() < 0.25:
            fw = add_reply(fw, "cq_cg0", "cg0", mutual=rng.random() < 0.4)
        export_gates.append("cg0")

    # 3. ChoiceHubs & HubGates (including reconvergent fanout).
    n_hubs = rng.randint(1, 2)
    hub_opts: dict[str, list[str]] = {}
    for h in range(n_hubs):
        hid = f"H{h}"
        opts: list[str] = []
        for o in range(rng.randint(2, 3)):
            oid = f"{hid}_o{o}"
            rels = (rng.choice(export_gates),) if (export_gates and rng.random() < 0.35) else ()
            fw = add_choice_option(fw, hid, oid, reliances=rels)
            if rng.random() < 0.3:
                fw = add_reply(fw, f"atk_{oid}", oid, mutual=rng.random() < 0.45)
            opts.append(oid)
        hub_opts[hid] = opts

    # Cross-hub gate if 2 hubs
    if n_hubs == 2 and rng.random() < 0.6:
        b = {o: rng.choice([True, False]) for o in hub_opts["H0"] if rng.random() < 0.85}
        fw = add_hub_gate(
            fw,
            HubGate("hg_cross", "H0", rng.choice(_RES_HUB_TEMPLATES), b),
            hub_opts["H1"][0],
            edge_kind=rng.choice(["attack", "reliance"]),
        )

    # Downstream Reply Forest tree with reconvergent feeds!
    fw = add_reply(fw, "y")
    fw = add_reply(fw, "o", "y")
    fw = add_reply(fw, "u", "o")
    targets = ["y", "o", "u"]
    for h in range(n_hubs):
        hid = f"H{h}"
        feeds = rng.randint(1, 2) if reconvergent else 1
        for f in range(feeds):
            gid = f"hg_{h}_{f}"
            b = {o: rng.choice([True, False]) for o in hub_opts[hid] if rng.random() < 0.85}
            fw = add_hub_gate(
                fw,
                HubGate(gid, hid, rng.choice(_RES_HUB_TEMPLATES), b),
                rng.choice(targets),
                edge_kind=rng.choice(["attack", "reliance"]),
            )
            if rng.random() < 0.2:
                fw = add_reply(fw, f"cq_{gid}", gid)
    if export_gates and rng.random() < 0.6:
        fw = add_reply(fw, "m_rec", rng.choice(targets), reliances=(rng.choice(export_gates),))
    return fw


@pytest.mark.parametrize("seed,count", [(2001, 150), pytest.param(2002, 1000, marks=pytest.mark.slow)])
def test_theorem2_soundness_exactness_and_monotonicity(seed: int, count: int):
    rng = random.Random(seed)
    for _ in range(count):
        fw = _random_v070_framework(rng, reconvergent=True)
        base = evaluate(fw)
        orc = evaluate_oracle(fw)
        k_fork = compute_fork_set(fw, base)
        k_min = compute_min_conditioning_set(fw, base)

        assert k_min <= k_fork
        assert is_conditioning_set(fw, base, k_fork)
        assert is_conditioning_set(fw, base, k_min)

        # Soundness of unconditioned L
        for arg, lbl in base.labels.items():
            assert orc.labels[arg].refines(lbl)

        # Read-once exactness
        if is_read_once(fw, base):
            assert base.labels == orc.labels

        # Exactness of K_min and K_fork
        res_min = evaluate_conditioned(fw, k_min)
        assert res_min.labels == orc.labels

        # Conditioning monotonicity & budget soundness (max_worlds=1 <= max_worlds=2 <= full)
        res_b1 = evaluate_conditioned(fw, max_worlds=1)
        res_b2 = evaluate_conditioned(fw, max_worlds=2)
        for arg in fw.arguments:
            assert res_b1.labels[arg].refines(base.labels[arg])
            assert res_b2.labels[arg].refines(res_b1.labels[arg])
            assert res_min.labels[arg].refines(res_b2.labels[arg])
            assert orc.labels[arg].refines(res_b1.labels[arg])


def test_k_min_strictly_smaller_than_k_fork():
    # Out-degree-1 hub H0 feeding fork hub H1 -> H0 is in K_fork but NOT in K_min!
    fw = add_choice_option(add_choice_option(DeCAF(), "H0", "a0"), "H0", "a1")
    fw = add_choice_option(add_choice_option(fw, "H1", "b0"), "H1", "b1")
    fw = add_hub_gate(fw, HubGate("g0", "H0", HubTemplate.ALL, {"a0": True, "a1": False}), "b0")
    fw = add_reply(add_reply(add_reply(fw, "y"), "o", "y"), "u", "o")
    fw = add_hub_gate(fw, HubGate("g1", "H1", HubTemplate.ALL, {"b0": True, "b1": False}), "y")
    fw = add_hub_gate(fw, HubGate("g2", "H1", HubTemplate.ALL, {"b0": False, "b1": True}), "u")
    base = evaluate(fw)
    assert compute_fork_set(fw, base) == frozenset({"H0", "H1"})
    assert compute_min_conditioning_set(fw, base) == frozenset({"H1"})
    assert evaluate_conditioned(fw).labels == evaluate_oracle(fw).labels


def test_record_active_and_history_reconvergent_conditioning():
    # Active + History gates on the SAME Record with an open Inquiry reconverging at y!
    fw = add_record(DeCAF(), "R")
    fw = open_inquiry(fw, "R", "q", value=5, rank=100)
    pred = ComparisonPredicate("value", ">", 3)
    fw = add_record_gate(fw, RecordGate("rg_act", "R", RecordScope.ACTIVE, RecordTemplate.ALL, pred))
    fw = add_record_gate(fw, RecordGate("rg_hist", "R", RecordScope.HISTORY, RecordTemplate.NONE, pred))
    fw = add_reply(fw, "y")
    fw = add_reply(fw, "m1", "y", reliances=("rg_act",))
    fw = add_reply(fw, "m2", "y", reliances=("rg_hist",))
    # In World q=IN -> rg_act=IN -> m1=IN -> y=OUT;
    # In World q=OUT -> rg_hist=IN (empty record NONE=IN!) -> m2=IN -> y=OUT!
    # So y MUST be OUT!
    assert evaluate(fw).labels["y"] is Label.UNDEC
    assert evaluate_conditioned(fw).labels["y"] is Label.OUT
    assert evaluate_conditioned(fw).labels == evaluate_oracle(fw).labels
