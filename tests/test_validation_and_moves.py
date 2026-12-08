"""Well-formedness, Border Law, gate isolation, and MoveEvent prefix replay tests (v0.7.0)."""

from __future__ import annotations

import pytest

from decaf import (
    AttackEdge,
    ChoiceHub,
    ComparisonPredicate,
    CompositeGate,
    CompositeTemplate,
    DeCAF,
    EntryKind,
    HubGate,
    HubTemplate,
    Label,
    MoveError,
    MoveEvent,
    Record,
    RecordEntry,
    RecordGate,
    RecordScope,
    RecordTemplate,
    Reliance,
    SupersedeBar,
    WellFormednessError,
    add_choice_option,
    add_entry,
    add_hub_gate,
    add_record,
    add_record_gate,
    add_reply,
    add_supersede,
    evaluate_conditioned,
    replay,
    validate,
)


def test_rejects_hub_gate_value_links_and_option_errors():
    fw = add_choice_option(DeCAF(), "H", "o1")
    fw = add_reply(fw, "y")
    bad_gate = HubGate("hg", "H", HubTemplate.ALL, {"o1": "rg_fake"})  # type: ignore[dict-item]
    with pytest.raises(MoveError, match="strictly bool"):
        add_hub_gate(fw, bad_gate, "y")


def test_rejects_dangling_bar_and_rank_collision():
    # Dangling bar (no entry with rank > bar.rank)
    bad = DeCAF(
        arguments=frozenset({"e1", "s1"}),
        records=(Record("R", (RecordEntry("e1", rank=100),), (SupersedeBar("s1", rank=200),)),),
    )
    with pytest.raises(WellFormednessError, match="no entry with rank"):
        validate(bad)

    # Bar shares rank with entry
    bad2 = DeCAF(
        arguments=frozenset({"e1", "e2", "s1"}),
        records=(
            Record(
                "R",
                (RecordEntry("e1", rank=100), RecordEntry("e2", rank=200)),
                (SupersedeBar("s1", rank=100),),
            ),
        ),
    )
    with pytest.raises(WellFormednessError, match="collides with an entry rank"):
        validate(bad2)


def test_border_law_blocks_reply_forest_to_records_feed():
    fw = add_record(DeCAF(), "R")
    fw = add_entry(fw, "R", "e1", value=1)
    fw = add_choice_option(fw, "H", "o1")
    # HubGate on Reply Forest Side CANNOT attack or rely into Records Side entry e1!
    with pytest.raises(MoveError, match="Border law"):
        add_hub_gate(fw, HubGate("hg", "H", HubTemplate.PRESENCE), "e1", edge_kind="attack")
    with pytest.raises(MoveError, match="Border law"):
        add_hub_gate(fw, HubGate("hg", "H", HubTemplate.PRESENCE), "e1", edge_kind="reliance")


def test_record_gate_cannot_make_attack_edge():
    bad = DeCAF(
        arguments=frozenset({"e1", "rg", "y"}),
        attacks=(AttackEdge("rg", "y"),),
        records=(Record("R", (RecordEntry("e1", rank=100),)),),
        record_gates=(RecordGate("rg", "R", RecordScope.ACTIVE, RecordTemplate.PRESENCE),),
    )
    with pytest.raises(WellFormednessError, match="cannot make a one-way attack"):
        validate(bad)


def test_inquiry_requires_mutual_rebut_lock():
    bad = DeCAF(
        arguments=frozenset({"q", "pend"}),
        attacks=(AttackEdge("q", "pend", mutual=False),),
        records=(Record("R", (RecordEntry("q", EntryKind.INQUIRY, rank=100, pending_lock="pend"),)),),
    )
    with pytest.raises(WellFormednessError, match="mutual rebut"):
        validate(bad)


def test_composite_validation_and_cycle_rejection():
    fw = add_record(DeCAF(), "R")
    fw = add_entry(fw, "R", "e1", value=1)
    fw = add_record_gate(fw, RecordGate("rg1", "R", RecordScope.ACTIVE, RecordTemplate.PRESENCE))
    # Cycle between two composites
    bad = DeCAF(
        arguments=fw.arguments | {"c1", "c2"},
        records=fw.records,
        record_gates=fw.record_gates,
        composites=(
            CompositeGate("c1", CompositeTemplate.ALL, ("c2",)),
            CompositeGate("c2", CompositeTemplate.ALL, ("c1",)),
        ),
    )
    with pytest.raises(WellFormednessError, match="cycle"):
        validate(bad)

    # Negative WSUM weight rejected
    bad_w = DeCAF(
        arguments=fw.arguments | {"c1"},
        records=fw.records,
        record_gates=fw.record_gates,
        composites=(CompositeGate("c1", CompositeTemplate.WSUM, ("rg1",), {"rg1": -1}, 1),),
    )
    with pytest.raises(WellFormednessError, match="non-negative"):
        validate(bad_w)


def test_move_event_deterministic_prefix_replay():
    pred = ComparisonPredicate("value", ">", 3)
    events = [
        MoveEvent("record", {"record_id": "R1", "variable": "lactate", "subject": "pt_1"}),
        MoveEvent("open_inquiry", {"record_id": "R1", "inquiry_id": "i1", "value": 4.2}),
        MoveEvent(
            "record_gate",
            {"gate_id": "rg1", "record_id": "R1", "classifier": pred, "matcher_spec": pred},
        ),
        MoveEvent("reply", {"arg_id": "A"}),
        MoveEvent("reply", {"arg_id": "mA", "target_id": "A", "reliances": ("rg1",)}),
        MoveEvent("confirm_inquiry", {"record_id": "R1", "inquiry_id": "i1", "confirm_id": "c1"}),
    ]
    p5 = replay(events[:5])
    assert evaluate_conditioned(p5).labels["A"] is Label.UNDEC
    p6 = replay(events)
    assert evaluate_conditioned(p6).labels["A"] is Label.OUT
    assert p6 == replay(events)


def test_choice_hub_requires_disjoint_reply_forest_roots():
    bad = DeCAF(
        arguments=frozenset({"e1"}),
        records=(Record("R", (RecordEntry("e1"),)),),
        choice_hubs=(ChoiceHub("H", ("e1",)),),
    )
    with pytest.raises(WellFormednessError):
        validate(bad)


def test_reliance_source_must_be_gate():
    fw = add_reply(add_reply(DeCAF(), "a"), "b")
    bad = DeCAF(arguments=fw.arguments, reliances=(Reliance("a", "b"),))
    with pytest.raises(WellFormednessError, match="RecordGate, CompositeGate, or HubGate"):
        validate(bad)


def test_add_supersede_requires_both_or_neither_ranks():
    fw = add_entry(add_record(DeCAF(), "R"), "R", "e1", value=1, rank=100)
    with pytest.raises(MoveError):
        add_supersede(fw, "R", "s1", "e2", bar_rank=150)
