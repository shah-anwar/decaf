"""Theorem 1 verification: single-entry Records & Boolean Composites flattening exactness."""

from __future__ import annotations

import random

import pytest

from decaf import (
    ComparisonPredicate,
    CompositeGate,
    CompositeTemplate,
    DeCAF,
    Label,
    RecordGate,
    RecordScope,
    RecordTemplate,
    add_composite,
    add_entry,
    add_record,
    add_record_gate,
    add_reply,
    evaluate,
    evaluate_oracle,
    flatten,
    grounded,
    sceptical_preferred,
)


def _random_theorem1_framework(rng: random.Random) -> DeCAF:
    fw = DeCAF()
    n_recs = rng.randint(2, 4)
    rg_ids: list[str] = []
    for i in range(n_recs):
        rid = f"R{i}"
        fw = add_record(fw, rid)
        eid = f"e{i}"
        fw = add_entry(fw, rid, eid, value=rng.choice([1, 5]))
        if rng.random() < 0.4:
            fw = add_reply(fw, f"r{i}", eid)
            if rng.random() < 0.4:
                fw = add_reply(fw, f"d{i}", f"r{i}")
        rg_id = f"rg{i}"
        fw = add_record_gate(
            fw,
            RecordGate(
                rg_id,
                rid,
                RecordScope.ACTIVE,
                RecordTemplate.ALL,
                ComparisonPredicate("value", ">", 3),
            ),
        )
        rg_ids.append(rg_id)

    comp_ids: list[str] = []
    for j in range(rng.randint(1, 2)):
        cid = f"cg{j}"
        chosen = tuple(rng.sample(rg_ids, k=rng.randint(2, len(rg_ids))))
        tmpl = rng.choice([CompositeTemplate.ALL, CompositeTemplate.ANY, CompositeTemplate.NONE])
        fw = add_composite(fw, CompositeGate(cid, tmpl, chosen))
        if rng.random() < 0.25:
            fw = add_reply(fw, f"cq_{cid}", cid)
        comp_ids.append(cid)

    sources = rg_ids + comp_ids
    roots: list[str] = []
    for k in range(rng.randint(2, 4)):
        root = f"y{k}"
        fw = add_reply(fw, root)
        roots.append(root)
        for m in range(rng.randint(1, 2)):
            mid = f"m{k}_{m}"
            rels = tuple(rng.sample(sources, k=rng.randint(1, min(2, len(sources)))))
            fw = add_reply(fw, mid, root, reliances=rels)
            if rng.random() < 0.3:
                fw = add_reply(fw, f"loc_{mid}", mid, mutual=rng.random() < 0.35)
    return fw


@pytest.mark.parametrize("seed,count", [(1001, 150), pytest.param(1002, 1000, marks=pytest.mark.slow)])
def test_theorem1_flattening_exactness(seed: int, count: int):
    rng = random.Random(seed)
    for _ in range(count):
        fw = _random_theorem1_framework(rng)
        ev = evaluate(fw)
        flat = flatten(fw)
        gr = grounded(flat)
        sp = sceptical_preferred(flat)
        orc = evaluate_oracle(fw)
        for arg in fw.arguments:
            assert ev.labels[arg] is gr[arg]
            assert ev.labels[arg] is sp[arg]
            assert ev.labels[arg] is orc.labels[arg]
            assert ev.labels[arg] in (Label.IN, Label.OUT, Label.UNDEC)
