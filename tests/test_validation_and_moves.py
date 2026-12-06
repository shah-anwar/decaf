"""Well-formedness boundaries, atomic move admission, and evaluation invariants."""

from dataclasses import replace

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
    Reliance,
    WellFormednessError,
    add_dependency,
    add_gate,
    add_option,
    add_reply,
    add_rival,
    compute_fork_set,
    compute_min_conditioning_set,
    conditioning_conditions,
    enumerate_resolutions,
    evaluate,
    evaluate_conditioned,
    evaluate_oracle,
    explain,
    is_conditioning_set,
    replay,
    validate,
)


@pytest.mark.parametrize(
    ("framework", "message"),
    [
        (
            DeCAF({"x", "y"}, (AttackEdge("x", "y"),), (Hub("H", ("x",), "choice"),)),
            "Channel law",
        ),
        (
            DeCAF(
                {"x", "y"},
                (AttackEdge("x", "y", True), AttackEdge("y", "x", True)),
                (Hub("H", ("x",), "choice"), Hub("I", ("y",), "choice")),
            ),
            "multiple options",
        ),
        (DeCAF({"x", "y"}, (AttackEdge("y", "x"), AttackEdge("y", "x"))), "duplicate"),
        (DeCAF({"x"}, (AttackEdge("x", "x"),)), "invalid edge"),
        (DeCAF({"x", "y"}, (AttackEdge("x", "y", True),)), "mutual attacks"),
        (DeCAF({"x", "y"}, (AttackEdge("x", "y"), AttackEdge("y", "x"))), "parallel"),
        (
            DeCAF({"x"}, hubs=(Hub("H", ("x",), "choice"), Hub("I", ("x",), "choice"))),
            "distinct",
        ),
        (DeCAF({"x", "z"}, hubs=(Hub("H", ("x", "z"), "choice"),)), "exhaustiveness"),
        (DeCAF({"x", "z"}, hubs=(Hub("H", ("x", "z"), "choice", "x"),)), "exhaustiveness"),
        (
            DeCAF({"x"}, hubs=(Hub("H", ("x",), "choice"),), argument_types={"x": "fact"}),
            "mismatched",
        ),
    ],
)
def test_invalid_frameworks(framework, message):
    with pytest.raises(WellFormednessError, match=message):
        validate(framework)


def test_channel_law_for_gates_and_reliances():
    base = add_option(add_reply(DeCAF(), "y"), "H", "x", hub_type="choice")
    gate = Gate("g", HubTemplate.PRESENCE, "H")
    orphan = replace(base, arguments=base.arguments | {"g"}, gates=(gate,))
    with pytest.raises(WellFormednessError, match="exactly one"):
        validate(orphan)
    with pytest.raises(WellFormednessError, match="gate cannot make a mutual attack"):
        validate(
            replace(orphan, attacks=(AttackEdge("y", "g", True), AttackEdge("g", "y", True)))
        )
    mixed = replace(orphan, attacks=(AttackEdge("g", "y"),), reliances=(Reliance("g", "y"),))
    with pytest.raises(WellFormednessError, match="exactly one"):
        validate(mixed)
    with pytest.raises(MoveError, match="reliance source"):
        add_reply(base, "m", reliances=("x",))
    with pytest.raises(WellFormednessError, match="parallel"):
        validate(
            replace(orphan, attacks=(AttackEdge("y", "g"),), reliances=(Reliance("g", "y"),))
        )


def test_border_and_macro_cycle():
    base = add_dependency(DeCAF(), "D", "d", "fact")
    base = add_option(base, "H", "x", hub_type="choice")
    with pytest.raises(MoveError, match="Border law"):
        add_gate(base, "g", "d", "attack", Gate("g", HubTemplate.PRESENCE, "H"))
    with pytest.raises(MoveError, match="Acyclic flow"):
        add_gate(base, "g", "x", "attack", Gate("g", HubTemplate.PRESENCE, "H"))
    assert validate(base).dependency_side == {("hub", "D"), ("tree", "d")}
    assert validate(base).reply_forest_side == {("hub", "H"), ("tree", "x")}


def test_parallel_macro_edges_from_emitters_values_and_sources():
    framework = add_dependency(DeCAF(), "D", "d", "fact")
    framework = add_rival(framework, "D", "r", False)
    framework = add_option(framework, "H", "x", hub_type="choice")
    framework = add_option(framework, "H", "z")
    framework = add_reply(framework, "y", reliances=("D",))
    framework = add_reply(framework, "m", "y", reliances=("D",))
    framework = add_gate(
        framework, "g", "y", "attack", Gate("g", HubTemplate.ALL, "H", {"x": "D", "z": "D"})
    )
    graph = validate(framework)
    target = ("tree", graph.tree_of["y"])
    assert graph.outgoing[("hub", "D")].count(target) == 4
    assert graph.outgoing[("hub", "H")].count(target) == 1
    base = evaluate(framework)
    assert compute_fork_set(framework, base) == {"D"}
    assert is_conditioning_set(framework, base, ()) is False
    assert is_conditioning_set(framework, base, {"D"}) is True


@pytest.mark.parametrize("shortcut", [False, True], ids=["parallel", "shortcut"])
def test_condition_b_checks_every_path_into_the_conditioning_set(shortcut):
    framework = DeCAF()
    hubs = ("X", "Y", "K") if shortcut else ("X", "K")
    for hub in hubs:
        framework = add_option(framework, hub, f"{hub}0", hub_type="choice")
        framework = add_option(framework, hub, f"{hub}1")

    feeds = [("X", "K"), ("X", "Y"), ("Y", "K")] if shortcut else [("X", "K")] * 2
    for i, (source, target) in enumerate(feeds):
        gate = Gate(f"g{i}", HubTemplate.ALL, source, {f"{source}0": True, f"{source}1": False})
        framework = add_gate(framework, gate.id, f"{target}0", "attack", gate)

    # The direct path skips Y in the shortcut case. Parallel paths visit the same vertices.
    assert conditioning_conditions(framework, evaluate(framework), {"K"}) == (
        False,
        not shortcut,
    )


@pytest.mark.parametrize("branching", [False, True], ids=["single-feed", "branch"])
def test_minimum_conditioning_set_closes_branches_upstream_of_a_fork(branching):
    framework = add_reply(DeCAF(), "y")
    for hub, first, second in (("X", "x1", "x2"), ("H_3", "h1", "h2")):
        framework = add_option(framework, hub, first, hub_type="choice")
        framework = add_option(framework, hub, second)
    feeds = [
        ("to_h1", "h1", "X", {"x1": True, "x2": False}),
        ("from_h1", "y", "H_3", {"h1": True, "h2": False}),
        ("from_h2", "y", "H_3", {"h1": False, "h2": True}),
    ]
    if branching:
        framework = add_reply(framework, "z")
        feeds.append(("to_z", "z", "X", {"x1": True, "x2": False}))
    for name, target, source, beta in feeds:
        framework = add_gate(
            framework, name, target, "attack", Gate(name, HubTemplate.ALL, source, beta)
        )

    base = evaluate(framework)
    assert compute_fork_set(framework, base) == {"X", "H_3"}
    assert conditioning_conditions(framework, base, {"H_3"}) == (True, not branching)
    assert is_conditioning_set(framework, base, {"H_3"}) is (not branching)
    minimum = compute_min_conditioning_set(framework, base)
    assert minimum == ({"X", "H_3"} if branching else {"H_3"})
    assert is_conditioning_set(framework, base, minimum)
    exact = evaluate_conditioned(framework, minimum)
    assert exact.labels == evaluate_oracle(framework).labels
    assert base.labels["y"] is Label.UNDEC and exact.labels["y"] is Label.OUT
    assert evaluate_conditioned(framework).conditioning_set == {"X", "H_3"}


def test_minimum_conditioning_set_counts_parallel_feeds_as_an_immediate_fork():
    framework = add_reply(DeCAF(), "y")
    framework = add_option(framework, "X", "x1", hub_type="choice")
    framework = add_option(framework, "X", "x2")
    for name, first in (("g1", True), ("g2", False)):
        gate = Gate(name, HubTemplate.ALL, "X", {"x1": first, "x2": not first})
        framework = add_gate(framework, name, "y", "attack", gate)

    graph = validate(framework)
    target = ("tree", graph.tree_of["y"])
    assert graph.outgoing[("hub", "X")] == (target, target)
    base = evaluate(framework)
    assert compute_min_conditioning_set(framework, base) == {"X"}
    assert is_conditioning_set(framework, base, ()) is False


def test_gate_mappings_and_strict_one_hub_input():
    base = add_dependency(add_dependency(DeCAF(), "D", "d", "fact"), "E", "e", "fact")
    base = add_option(add_reply(base, "y"), "H", "x", hub_type="choice")
    for bad_beta, message in [
        ({"x": "missing"}, "beta must name"),
        ({"x": "H"}, "beta must name"),
        ({"z": True}, "outside"),
    ]:
        with pytest.raises(MoveError, match=message):
            add_gate(base, "g", "y", "attack", Gate("g", HubTemplate.ALL, "H", bad_beta))
    for bad in (("x", "e"), ("d", "d"), ("d",)):
        with pytest.raises(MoveError, match="1-Hub members"):
            add_gate(
                base,
                "g",
                "y",
                "attack",
                Gate("g", DependencyTemplate.DEP_ALL, dependencies=bad),
            )
    with pytest.raises(MoveError, match="non-negative"):
        add_gate(
            base,
            "g",
            "y",
            "attack",
            Gate(
                "g",
                DependencyTemplate.WSUM,
                dependencies=("d", "e"),
                weights={"d": -1, "e": 1},
                threshold=0,
            ),
        )
    with pytest.raises(MoveError, match="integer threshold"):
        add_gate(
            base,
            "g",
            "y",
            "attack",
            Gate("g", DependencyTemplate.AT_LEAST, dependencies=("d", "e"), threshold=2.5),
        )
    with_gate = add_gate(
        base, "g", "y", "attack", Gate("g", DependencyTemplate.DEP_ALL, dependencies=("d", "e"))
    )
    with pytest.raises(MoveError, match="1-Hub members"):
        add_rival(with_gate, "D", "r", False, exhaustiveness_id="eps")
    assert "r" not in with_gate.arguments and "eps" not in with_gate.arguments


def test_atomic_dependency_rejection_and_immutable_inputs():
    base = add_reply(DeCAF(), "y")
    beta = {"d": True}
    hub = Hub("D", ("d",), "fact", beta=beta)
    beta["d"] = False
    candidate = add_reply(base, "x", "y", new_1hubs=(hub,), reliances=("D",))
    assert evaluate(candidate).emitter_labels["D"] is Label.IN
    with pytest.raises(TypeError):
        candidate.hubs[0].beta["d"] = False
    with pytest.raises(MoveError, match="reliance source"):
        add_reply(base, "z", "y", new_1hubs=(hub,), reliances=("missing",))
    assert base.arguments == {"y"}
    with pytest.raises(MoveError, match="earlier"):
        add_reply(base, "z", "d", new_1hubs=(hub,))
    with pytest.raises(MoveError, match="prefix length"):
        replay((MoveEvent("reply", "y"),), prefix=2)
    with pytest.raises(MoveError, match="invalid move record"):
        MoveEvent.from_dict({"kind": "reply", "arg_id": "a", "mutual": "false"})


def test_disjoint_cones_and_global_budget():
    base = DeCAF()
    for tag in ("A", "B"):
        base = add_option(base, tag, f"{tag}1", hub_type="choice")
        base = add_option(base, tag, f"{tag}2")
        base = add_reply(base, f"{tag}y")
        base = add_gate(
            base,
            f"g{tag}",
            f"{tag}y",
            "attack",
            Gate(
                f"g{tag}",
                HubTemplate.ALL,
                tag,
                {f"{tag}1": True, f"{tag}2": False},
            ),
        )
    # A third independent three-choice cone makes decomposition cost 2+2+3 instead of 12.
    base = add_reply(base, "Cy")
    for arg in ("C1", "C2", "C3"):
        base = add_option(base, "C", arg, hub_type="choice")
    base = add_gate(base, "gC", "Cy", "attack", Gate("gC", HubTemplate.PRESENCE, "C"))
    full = evaluate_conditioned(base, {"A", "B", "C"}, trace=True)
    assert full.world_count == 7 and len(full.world_traces) == 7
    assert all(len(world.choices) == 1 for world in full.world_traces)
    assert len(explain(base, full, "Cy").children) == 3
    capped = evaluate_conditioned(base, {"A", "B", "C"}, max_worlds=3)
    assert capped.world_count == 2 and capped.budget_exhausted
    assert len(capped.conditioning_set) == 1 and capped.budget_undec
    assert capped.labels == full.labels
    assert evaluate_conditioned(base, {"A"}, max_worlds=0).world_count == 0
    with pytest.raises(DecafError, match="unknown conditioning"):
        evaluate_conditioned(base, {"missing"})
    with pytest.raises(DecafError, match="non-negative"):
        evaluate_conditioned(base, {"A"}, max_worlds=-1)


def test_oracle_counts_all_undefined_entries_and_strict_orientations():
    base = add_option(DeCAF(), "H", "a", hub_type="choice")
    base = add_option(base, "H", "b")
    base = add_reply(add_reply(base, "y"), "r", "a", mutual=True)
    base = add_gate(base, "g", "y", "attack", Gate("g", HubTemplate.ALL, "H"))
    worlds = list(enumerate_resolutions(base))
    assert (
        len(worlds) == 12
    )  # Four map completions, with two choices in one orientation and one in the other.
    assert len({tuple(world.completions.items()) for world in worlds}) == 4
    assert {world.orientations for world in worlds} == {(("a", "r"),), (("r", "a"),)}
    with pytest.raises(DecafError, match="exceed the cap"):
        list(enumerate_resolutions(base, max_resolutions=11))
