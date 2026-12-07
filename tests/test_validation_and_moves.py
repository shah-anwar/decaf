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
    annotate_gate,
    apply_move,
    compute_fork_set,
    compute_min_conditioning_set,
    conditioning_conditions,
    enumerate_resolutions,
    evaluate,
    evaluate_conditioned,
    evaluate_oracle,
    explain,
    is_conditioning_set,
    is_read_once,
    render_text,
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
    assert evaluate_conditioned(framework).conditioning_set == minimum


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


def test_gate_mappings_and_dependency_hub_inputs():
    base = add_dependency(add_dependency(DeCAF(), "D", "d", "fact"), "E", "e", "fact")
    base = add_option(add_reply(base, "y"), "H", "x", hub_type="choice")
    for bad_beta, message in [
        ({"x": "missing"}, "beta must name"),
        ({"x": "H"}, "beta must name"),
        ({"z": True}, "outside"),
    ]:
        with pytest.raises(MoveError, match=message):
            add_gate(base, "g", "y", "attack", Gate("g", HubTemplate.ALL, "H", bad_beta))
    for bad in (("H", "E"), ("D", "D"), ("D",), ("d", "e")):
        with pytest.raises(MoveError, match="dependency hubs"):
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
                dependencies=("D", "E"),
                weights={"D": -1, "E": 1},
                threshold=0,
            ),
        )
    with pytest.raises(MoveError, match="integer threshold"):
        add_gate(
            base,
            "g",
            "y",
            "attack",
            Gate("g", DependencyTemplate.AT_LEAST, dependencies=("D", "E"), threshold=2.5),
        )
    # Append-only rival growth on a 1-Hub referenced by a dependency gate stays valid.
    with_gate = add_gate(
        base, "g", "y", "attack", Gate("g", DependencyTemplate.DEP_ALL, dependencies=("D", "E"))
    )
    assert evaluate(with_gate).labels["y"] is Label.OUT
    grown = add_rival(with_gate, "D", "r", False, exhaustiveness_id="eps")
    assert evaluate(grown).labels == evaluate_oracle(grown).labels
    assert evaluate(grown).labels["y"] is Label.UNDEC
    assert evaluate(add_reply(grown, "rebut_d", "d")).labels["y"] is Label.IN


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


def test_directional_reply_forest_rejects_non_rooted_trees():
    # B <- A -> C is an undirected tree but cannot be built by single-target replies.
    non_rooted = DeCAF({"A", "B", "C"}, (AttackEdge("A", "B"), AttackEdge("A", "C")))
    with pytest.raises(WellFormednessError, match="directionally rooted"):
        validate(non_rooted)
    # p1 <- u <-> v -> p2 also has a mutual cluster with two outgoing non-mutual attacks.
    bad_cluster = DeCAF(
        {"p1", "p2", "u", "v"},
        (
            AttackEdge("u", "p1"),
            AttackEdge("v", "p2"),
            AttackEdge("u", "v", True),
            AttackEdge("v", "u", True),
        ),
    )
    with pytest.raises(WellFormednessError, match="directionally rooted"):
        validate(bad_cluster)
    # Hub option x mutually rebutted by y which attacks p cannot be the root of its tree.
    bad_option_root = DeCAF(
        {"x", "y", "p"},
        (AttackEdge("x", "y", True), AttackEdge("y", "x", True), AttackEdge("y", "p")),
        (Hub("H", ("x",), "choice"),),
    )
    with pytest.raises(WellFormednessError, match="root of their tree"):
        validate(bad_option_root)


def test_annotate_gate_move_is_append_only_and_replayable():
    framework = add_dependency(DeCAF(), "D", "d", "fact")
    framework = add_option(framework, "H", "x1", hub_type="choice")
    framework = add_option(framework, "H", "x2", exhaustiveness_id="eh")
    framework = add_reply(framework, "y")
    framework = add_gate(
        framework, "g", "y", "attack", Gate("g", HubTemplate.ALL, "H", {"x1": True, "x2": True})
    )
    assert evaluate(framework).labels["y"] is Label.OUT
    # Adding x3 leaves beta_g(x3) undefined, turning g and y UNDEC.
    framework = add_option(framework, "H", "x3")
    assert evaluate(framework).labels["y"] is Label.UNDEC
    # Append-only Annotate fills the missing entry without rewriting earlier links.
    annotated = annotate_gate(framework, "g", "x3", "D")
    assert evaluate(annotated).labels["y"] is Label.OUT
    # Overwriting an existing annotation is forbidden.
    with pytest.raises(MoveError, match="already annotates"):
        annotate_gate(annotated, "g", "x1", False)
    # MoveEvent round-trip and replay.
    event = MoveEvent("annotate", "g", option_id="x3", annotation_value="D")
    assert MoveEvent.from_dict(event.to_dict()) == event
    assert apply_move(framework, event) == annotated


def test_display_label_requires_exhaustiveness():
    framework = add_option(DeCAF(), "H", "x1", hub_type="choice")
    framework = add_option(framework, "H", "x2", exhaustiveness_id="eh")
    framework = add_reply(framework, "defeat_x2", "x2")
    # With unattacked exhaustiveness, unique clean survivor x1 is display-IN.
    clean = evaluate(framework)
    assert clean.display_labels["x1"] is Label.IN
    assert clean.display_labels["x2"] is Label.OUT
    # Challenging exhaustiveness permits c_sigma(H) = bot, so display_labels[x1] is UNDEC.
    challenged = evaluate(add_reply(framework, "missing_opt", "eh"))
    assert challenged.labels["x1"] is Label.IN
    assert challenged.display_labels["x1"] is Label.UNDEC


def test_well_founded_explanation_avoids_mutual_rebut_cycle_and_tags_undec_causes():
    # A <-> B with C -> B: grounded labels are A=IN, B=OUT, C=IN.
    # Alphabetically A < C, so unranked min() would explain B=OUT via A (circular).
    framework = add_reply(DeCAF(), "A")
    framework = add_reply(framework, "B", "A", mutual=True)
    framework = add_reply(framework, "C", "B")
    res = evaluate(framework)
    assert (res.labels["A"], res.labels["B"], res.labels["C"]) == (Label.IN, Label.OUT, Label.IN)
    tree = explain(framework, res, "A")
    text = render_text(tree)
    assert "open mutual rebut" not in text
    assert "C holds" in text

    def collect_reasons(node):
        out = {node.reason}
        for child in node.children:
            out |= collect_reasons(child)
        return out

    # Verify distinct UNDEC causes are tagged explicitly.
    open_rebut = add_reply(add_reply(DeCAF(), "u"), "v", "u", mutual=True)
    assert "open mutual rebut" in collect_reasons(explain(open_rebut, evaluate(open_rebut), "u"))

    competing = add_option(add_option(add_reply(DeCAF(), "y"), "H", "x1", hub_type="choice"), "H", "x2", exhaustiveness_id="eh")
    competing = add_gate(competing, "g", "y", "attack", Gate("g", HubTemplate.ALL, "H", {"x1": True}))
    reasons = collect_reasons(explain(competing, evaluate(competing), "y"))
    assert {"competing hub choices", "undefined annotation"} <= reasons

    challenged_eps = add_reply(
        add_gate(
            add_option(add_option(add_reply(DeCAF(), "y"), "H", "x1", hub_type="choice"), "H", "x2", exhaustiveness_id="eh"),
            "g",
            "y",
            "attack",
            Gate("g", HubTemplate.PRESENCE, "H"),
        ),
        "omit",
        "eh",
    )
    assert "challenged exhaustiveness" in collect_reasons(
        explain(challenged_eps, evaluate(challenged_eps), "y")
    )

    uncertain_dep = add_reply(
        add_reply(add_dependency(DeCAF(), "D", "d", "fact"), "r", "d", mutual=True),
        "m",
        reliances=("D",),
    )
    assert "uncertain dependency" in collect_reasons(
        explain(uncertain_dep, evaluate(uncertain_dep), "m")
    )


def test_read_once_complete_bipartite_ktt_has_zero_conditioning_set():
    # K_{t,t} read-once witness: t binary dependency hubs emitting to t independent trees.
    t = 4
    framework = DeCAF()
    for i in range(t):
        framework = add_dependency(framework, f"D{i}", f"d{i}", "fact")
        framework = add_rival(framework, f"D{i}", f"r{i}", False, exhaustiveness_id=f"e{i}")
    for j in range(t):
        framework = add_reply(framework, f"t{j}", reliances=tuple(f"D{i}" for i in range(t)))
    base = evaluate(framework)
    assert is_read_once(framework, base)
    assert compute_min_conditioning_set(framework, base) == frozenset()
    assert base.labels == evaluate_oracle(framework).labels


def test_display_labels_under_k_min_equal_exact_sceptical_selection():
    # Verify Corollary 2: Ex(H)-guarded display_labels on exact K_min consensus
    # coincide with sceptical selection on all options (including challenged exhaustiveness).
    for challenge_eps in (False, True):
        fw = add_reply(DeCAF(), "y")
        fw = add_option(fw, "H1", "a1", hub_type="choice")
        fw = add_option(fw, "H1", "a2", exhaustiveness_id="e1")
        fw = add_option(fw, "H2", "b1", hub_type="choice")
        fw = add_option(fw, "H2", "b2", exhaustiveness_id="e2")
        fw = add_gate(fw, "g_kill", "b2", "attack", Gate("g_kill", HubTemplate.ALL, "H1", {"a1": True, "a2": True}))
        fw = add_gate(fw, "g_y1", "y", "attack", Gate("g_y1", HubTemplate.ALL, "H1", {"a1": True, "a2": False}))
        fw = add_gate(fw, "g_y2", "y", "attack", Gate("g_y2", HubTemplate.ALL, "H2", {"b1": True, "b2": False}))
        if challenge_eps:
            fw = add_reply(fw, "omit_e2", "e2")

        exact = evaluate_conditioned(fw)
        option_hub = {opt: h.id for h in fw.hubs for opt in h.options}
        sel = {}
        for world in enumerate_resolutions(fw):
            for arg, lbl in world.labels.items():
                obs = (
                    (Label.IN if world.choices[option_hub[arg]] == arg else Label.OUT)
                    if arg in option_hub
                    else lbl
                )
                if sel.setdefault(arg, obs) is not obs:
                    sel[arg] = Label.UNDEC
        assert exact.display_labels == sel


def test_proposition3_serial_diamond_path_decomposition_width_at_most_3():
    # Build the connected serial chain of m binary diamond hubs from Proposition 3(2)
    # and verify the explicit path decomposition (max bag size 4 => pathwidth/tw <= 3).
    from itertools import permutations

    m = 6
    fw = DeCAF()
    for i in range(m):
        fw = add_option(fw, f"H{i}", f"x{i}_1", hub_type="choice")
        fw = add_option(fw, f"H{i}", f"x{i}_2", exhaustiveness_id=f"e{i}")
        fw = add_reply(fw, f"y{i}")
        fw = add_gate(
            fw,
            f"g{i}_1",
            f"y{i}",
            "attack",
            Gate(f"g{i}_1", HubTemplate.ALL, f"H{i}", {f"x{i}_1": True, f"x{i}_2": False}),
        )
        fw = add_gate(
            fw,
            f"g{i}_2",
            f"y{i}",
            "attack",
            Gate(f"g{i}_2", HubTemplate.ALL, f"H{i}", {f"x{i}_1": False, f"x{i}_2": True}),
        )
    for i in range(m - 1):
        fw = add_gate(
            fw,
            f"c{i}",
            f"y{i + 1}",
            "attack",
            Gate(f"c{i}", HubTemplate.ALL, f"H{i}", {f"x{i}_1": True, f"x{i}_2": False}),
        )
    assert len(compute_min_conditioning_set(fw, evaluate(fw))) == m

    # Build Definition 12 clique encoding vertices & undirected edges
    verts = set(fw.arguments)
    edges: set[frozenset[str]] = {frozenset((e.source, e.target)) for e in fw.attacks}
    for i in range(m):
        for a, b in permutations((f"x{i}_1", f"x{i}_2"), 2):
            edges.add(frozenset((a, b)))
        for k, opt in ((1, f"x{i}_1"), (2, f"x{i}_2")):
            h = f"h{i}_{k}"
            verts.add(h)
            edges.add(frozenset((opt, h)))
            edges.add(frozenset((h, f"g{i}_{k}")))
        if i < m - 1:
            hc = f"hc{i}"
            verts.add(hc)
            edges.add(frozenset((f"x{i}_1", hc)))
            edges.add(frozenset((hc, f"c{i}")))

    # Explicit path-decomposition bags B_{i,0}..B_{i,6} + singleton exhaustiveness bags
    bags: list[frozenset[str]] = []
    for i in range(m):
        if i > 0:
            bags.append(frozenset((f"c{i - 1}", f"y{i}")))
        bags.append(frozenset((f"y{i}", f"x{i}_1", f"x{i}_2")))
        bags.append(frozenset((f"y{i}", f"x{i}_1", f"x{i}_2", f"h{i}_2")))
        bags.append(frozenset((f"y{i}", f"x{i}_1", f"h{i}_2", f"g{i}_2")))
        bags.append(frozenset((f"y{i}", f"x{i}_1", f"h{i}_1")))
        bags.append(frozenset((f"y{i}", f"x{i}_1", f"h{i}_1", f"g{i}_1")))
        if i < m - 1:
            bags.append(frozenset((f"x{i}_1", f"hc{i}", f"c{i}")))
    for i in range(m):
        bags.append(frozenset((f"e{i}",)))

    # 1. Width <= 3 (max bag size <= 4)
    assert max(len(b) for b in bags) == 4
    # 2. Vertex coverage
    assert set().union(*bags) == verts
    # 3. Edge coverage
    for edge in edges:
        assert any(edge <= b for b in bags), edge
    # 4. Running intersection property (every vertex appears in a contiguous range of bags)
    for v in verts:
        indices = [idx for idx, b in enumerate(bags) if v in b]
        assert indices == list(range(indices[0], indices[-1] + 1)), (v, indices)


def test_approximate_conditioning_explanation_distinguished_from_exact():
    # In Figure 3 (H3 -> q2 in H4, both -> y), {H4} is NOT a conditioning set.
    fw = add_reply(DeCAF(), "y")
    fw = add_option(add_option(fw, "H3", "p1", hub_type="choice"), "H3", "p2", exhaustiveness_id="e3")
    fw = add_option(add_option(fw, "H4", "q1", hub_type="choice"), "H4", "q2", exhaustiveness_id="e4")
    fw = add_gate(fw, "gc", "q2", "attack", Gate("gc", HubTemplate.ALL, "H3", {"p1": False, "p2": True}))
    fw = add_gate(fw, "g3", "y", "attack", Gate("g3", HubTemplate.ALL, "H3", {"p1": True, "p2": False}))
    fw = add_gate(fw, "g4", "y", "attack", Gate("g4", HubTemplate.ALL, "H4", {"q1": True, "q2": False}))

    approx = evaluate_conditioned(fw, {"H4"}, trace=True)
    exact = evaluate_conditioned(fw, {"H3"}, trace=True)
    assert explain(fw, approx, "y").reason == "approximate conditioned"
    assert "sound approximate runs" in render_text(explain(fw, approx, "y"))
    assert explain(fw, exact, "y").reason == "conditioned"


def test_gate_reliance_cannot_overlap_or_reciprocate_ordinary_attack():
    # g ->> y combined with y -> g would expand into an odd 3-cycle g -> neg_g -> y -> g.
    base = add_option(DeCAF(), "H", "x", hub_type="choice")
    base = add_reply(base, "y")
    base = add_gate(base, "g", "y", "reliance", Gate("g", HubTemplate.PRESENCE, "H"))
    reciprocal = replace(base, attacks=(*base.attacks, AttackEdge("y", "g")))
    with pytest.raises(WellFormednessError, match="parallel reply or gate-reliance"):
        validate(reciprocal)
    overlapping = replace(base, attacks=(*base.attacks, AttackEdge("g", "y")))
    with pytest.raises(WellFormednessError, match="exactly one outgoing edge"):
        validate(overlapping)


def test_dependency_side_reconvergence_requires_conditioning():
    # Rival dependency hub H1 reconverges on downstream Dependency-Side 1-Hub d2:
    # H1 ->> m -> d2 and H1 ->> p -> n -> d2. Both resolutions make d2 OUT, while per-hub is UNDEC.
    fw = add_dependency(DeCAF(), "H1", "d1_pos", "fact_claim")
    fw = add_rival(fw, "H1", "d1_neg", False, exhaustiveness_id="e1")
    fw = add_dependency(fw, "H2", "d2", "fact_claim")
    fw = add_reply(fw, "m", "d2", reliances=("H1",))
    fw = add_reply(fw, "n", "d2")
    fw = add_reply(fw, "p", "n", reliances=("H1",))

    graph = validate(fw)
    assert ("tree", graph.tree_of["d2"]) in graph.dependency_side
    base = evaluate(fw)
    assert base.labels["d2"] is Label.UNDEC
    assert compute_min_conditioning_set(fw, base) == frozenset({"H1"})
    exact = evaluate_conditioned(fw)
    oracle = evaluate_oracle(fw)
    assert exact.labels["d2"] is Label.OUT
    assert exact.labels == oracle.labels
