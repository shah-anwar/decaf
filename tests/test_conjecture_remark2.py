"""Compare joint choice and preferred labellings for the Boolean clique encoding."""

import random
from collections import Counter
from graphlib import CycleError, TopologicalSorter
from itertools import pairwise, permutations

import pytest
from test_examples import analgesia_framework, choice_hub
from test_examples import gate as hub_gate

from decaf import (
    DeCAF,
    DependencyTemplate,
    DungAF,
    Gate,
    HubTemplate,
    Label,
    add_dependency,
    add_gate,
    add_option,
    add_reply,
    add_rival,
    compute_fork_set,
    enumerate_resolutions,
    evaluate,
    evaluate_conditioned,
    evaluate_oracle,
    is_read_once,
    preferred_extensions,
    sceptical_preferred,
)

IN, OUT, UNDEC = Label.IN, Label.OUT, Label.UNDEC
TEMPLATES = (HubTemplate.ALL, HubTemplate.PRESENCE, HubTemplate.ABSENCE, HubTemplate.ABSENCE_V)
BOOLEAN_DEPENDENCIES = (
    DependencyTemplate.DEP_ALL,
    DependencyTemplate.DEP_ANY,
    DependencyTemplate.DEP_NONE,
)


def _clique_encoding(framework):
    """Keep reply attacks, add option cliques, and compile Boolean gates into NOR gadgets."""
    arguments = set(framework.arguments)
    attacks = {(edge.source, edge.target) for edge in framework.attacks}
    hubs = {hub.id: hub for hub in framework.hubs}

    def node(name):
        while name in arguments:
            name += "#"
        arguments.add(name)
        return name

    def nor(inputs, output):
        attacks.update((arg, output) for arg in inputs)

    def negate(source, name):
        negation = node(name)
        nor((source,), negation)
        return negation

    def or_into(inputs, output, name):
        nobody = node(name)
        nor(inputs, nobody)
        nor((nobody,), output)

    def and_into(inputs, output, name):
        nor((negate(arg, f"not({name},{i})") for i, arg in enumerate(inputs)), output)

    emitters = {}
    attacked = {target for _, target in attacks} | {link.target for link in framework.reliances}
    for hub in framework.hubs:
        if len(hub.options) >= 2:
            assert hub.exhaustiveness is not None and hub.exhaustiveness not in attacked
            attacks.update(permutations(hub.options, 2))
        if hub.is_dependency:
            emitter = emitters[hub.id] = node(f"emit({hub.id})")
            or_into(
                (arg for arg in hub.options if hub.beta[arg]), emitter, f"none_pos({hub.id})"
            )

    for gate in framework.gates:
        if gate.source_hub is None:
            assert gate.template in BOOLEAN_DEPENDENCIES
            dep_emitters = [emitters[hub_id] for hub_id in gate.dependencies]
            if gate.template is DependencyTemplate.DEP_ALL:
                and_into(dep_emitters, gate.id, gate.id)
            elif gate.template is DependencyTemplate.DEP_ANY:
                or_into(dep_emitters, gate.id, f"none_Delta({gate.id})")
            else:
                nor(dep_emitters, gate.id)
            continue

        options = hubs[gate.source_hub].options
        assert gate.template in TEMPLATES
        good = []
        for arg in options:
            annotation = gate.beta.get(arg)
            if (
                gate.template in (HubTemplate.PRESENCE, HubTemplate.ABSENCE)
                or annotation is True
            ):
                good.append(arg)
            elif annotation is not False:
                key = f"{gate.id},{arg}"
                if annotation is None:
                    value = node(f"u({key})")
                    opposite = node(f"u_bar({key})")
                    attacks.update(((value, opposite), (opposite, value)))
                else:
                    value = emitters[annotation]
                positive = node(f"good({key})")
                and_into((arg, value), positive, key)
                good.append(positive)
        if gate.template in (HubTemplate.ALL, HubTemplate.PRESENCE):
            or_into(good, gate.id, f"none_good({gate.id})")
        else:
            some_good = node(f"some_good({gate.id})")
            or_into(good, some_good, f"none_good({gate.id})")
            nor((some_good,), gate.id)
    for link in framework.reliances:
        source = emitters.get(link.source, link.source)
        helper = negate(source, f"reliance({link.source},{link.target})")
        nor((helper,), link.target)
    return DungAF(arguments, attacks)


def _joint_consensus(framework):
    """Return internal and selection labellings from the same exhaustive resolution stream."""
    option_hubs = {arg: hub.id for hub in framework.hubs for arg in hub.options}
    internal, selection = {}, {}
    count = 0
    for world in enumerate_resolutions(framework):
        count += 1
        for arg, label in world.labels.items():
            if internal.setdefault(arg, label) is not label:
                internal[arg] = UNDEC
            selected = label
            if arg in option_hubs:
                selected = IN if world.choices[option_hubs[arg]] == arg else OUT
            if selection.setdefault(arg, selected) is not selected:
                selection[arg] = UNDEC
    return internal, selection, count


def _component_extensions(encoded):
    """Use the preferred solver per component when all internal attacks are mutual."""
    neighbours = {arg: set() for arg in encoded.arguments}
    for source, target in encoded.attacks:
        if source == target:
            return preferred_extensions(encoded)
        if (target, source) in encoded.attacks:
            neighbours[source].add(target)

    parts = []
    part_of = {}
    for arg in sorted(encoded.arguments):
        if arg in part_of:
            continue
        members = [arg]
        part_of[arg] = len(parts)
        for member in members:
            for neighbour in sorted(neighbours[member]):
                if neighbour not in part_of:
                    part_of[neighbour] = len(parts)
                    members.append(neighbour)
        parts.append(members)

    schedule = TopologicalSorter({i: () for i in range(len(parts))})
    local_attacks = [set() for _ in parts]
    upstream = {arg: set() for arg in encoded.arguments}
    for source, target in sorted(encoded.attacks):
        origin, destination = part_of[source], part_of[target]
        if origin == destination:
            if source not in neighbours[target]:
                return preferred_extensions(encoded)
            local_attacks[origin].add((source, target))
        else:
            schedule.add(destination, origin)
            upstream[target].add(source)
    try:
        order = tuple(schedule.static_order())
    except CycleError:
        return preferred_extensions(encoded)

    # In topological order, upstream acceptance rules out attacked vertices.
    # Among the remaining vertices in a symmetric component, every preferred
    # extension is a maximal independent set and attacks all omitted vertices.
    # Downstream vertices cannot defend against an upstream attacker, so a
    # preferred extension of the whole AF must make one such choice per part.
    extensions = [frozenset()]
    for part in order:
        solved = {}
        combined = []
        for prefix in extensions:
            viable = frozenset(arg for arg in parts[part] if not upstream[arg] & prefix)
            if viable not in solved:
                attacks = {
                    (a, b) for a, b in local_attacks[part] if a in viable and b in viable
                }
                solved[viable] = preferred_extensions(DungAF(viable, attacks))
            combined.extend(prefix | local for local in solved[viable])
        extensions = combined
    return tuple(extensions)


def _check_preferred(framework, consensus, context, *, check_direct=False):
    encoded = _clique_encoding(framework)
    extensions = _component_extensions(encoded)
    if check_direct:
        assert set(extensions) == set(preferred_extensions(encoded)), context
    always_in = set(encoded.arguments)
    always_out = set(encoded.arguments)
    for extension in extensions:
        always_in.intersection_update(extension)
        always_out.intersection_update(
            target for source, target in encoded.attacks if source in extension
        )
    preferred = {
        arg: IN if arg in always_in else OUT if arg in always_out else UNDEC
        for arg in framework.arguments
    }
    discrepancies = {
        arg: (label, preferred[arg])
        for arg, label in consensus.items()
        if preferred[arg] is not label
    }
    assert not discrepancies, (context, discrepancies, framework)
    return preferred


def _smallest_hub():
    framework = add_option(DeCAF(), "H", "a", hub_type="choice")
    return add_option(framework, "H", "b", exhaustiveness_id="eps")


def test_minimal_literal_counterexample():
    framework = _smallest_hub()
    assert not framework.attacks and is_read_once(framework, evaluate(framework))
    worlds = list(enumerate_resolutions(framework))
    assert [world.choices["H"] for world in worlds] == ["a", "b"]
    assert all(world.labels == {"a": IN, "b": IN, "eps": IN} for world in worlds)
    encoded = _clique_encoding(framework)
    assert set(preferred_extensions(encoded)) == {
        frozenset({"a", "eps"}),
        frozenset({"b", "eps"}),
    }
    assert sceptical_preferred(encoded) == {"a": UNDEC, "b": UNDEC, "eps": IN}

    # Preserve the same discrepancy on a framework with a live resolution gate.
    gated = add_gate(
        add_reply(framework, "y"),
        "g",
        "y",
        "attack",
        Gate("g", HubTemplate.PRESENCE, "H", {"a": True, "b": True}),
    )
    assert is_read_once(gated, evaluate(gated))
    expected = evaluate_oracle(gated).labels
    preferred = sceptical_preferred(_clique_encoding(gated))
    assert {arg for arg in gated.arguments if expected[arg] is not preferred[arg]} == {"a", "b"}
    assert expected["y"] is preferred["y"] is OUT


def _sample(rng):
    framework = DeCAF()
    hubs = []
    for i in range(rng.randint(1, 3)):
        hub = f"H{i}"
        options = tuple(f"h{i}o{j}" for j in range(rng.randint(2, 4)))
        hubs.append((hub, options))
        for arg in options:
            framework = add_option(framework, hub, arg, hub_type="choice")
            if rng.random() < 0.36:
                framework = add_reply(framework, f"r{arg}", arg, mutual=rng.random() < 0.53)
                if rng.random() < 0.15:
                    framework = add_reply(framework, f"cq{arg}", f"r{arg}")
    for i, (hub, options) in enumerate(hubs):
        side = f"y{i}"
        framework = add_reply(framework, side)
        if i + 1 < len(hubs) and rng.random() < 0.65:
            name = f"bridge{i}"
            target = rng.choice(hubs[i + 1][1])
            framework = add_gate(
                framework,
                name,
                target,
                rng.choice(("attack", "reliance")),
                Gate(
                    name,
                    rng.choice(TEMPLATES),
                    hub,
                    {arg: rng.random() < 0.55 for arg in options},
                ),
            )
        name = f"g{i}"
        framework = add_gate(
            framework,
            name,
            side,
            rng.choice(("attack", "reliance")),
            Gate(
                name, rng.choice(TEMPLATES), hub, {arg: rng.random() < 0.55 for arg in options}
            ),
        )
        if rng.random() < 0.25:
            framework = add_reply(framework, f"cq{i}", name)
    return framework


@pytest.mark.slow
def test_seeded_remark2_probe():
    rng = random.Random(3001)
    count = 1250
    internal_mismatches = 0
    total_resolutions = 0
    max_resolutions = 0
    for index in range(count):
        framework = _sample(rng)
        base = evaluate(framework)
        assert is_read_once(framework, base)
        internal, selection, resolutions = _joint_consensus(framework)
        total_resolutions += resolutions
        max_resolutions = max(max_resolutions, resolutions)
        assert base.labels == internal
        preferred = _check_preferred(framework, selection, (3001, index))
        if any(preferred[arg] is not internal[arg] for arg in framework.arguments):
            internal_mismatches += 1
    assert internal_mismatches > 0
    print(
        f"Remark 2 seed=3001: {count} read-once graphs, {total_resolutions} joint resolutions, "
        f"max {max_resolutions}, {internal_mismatches} internal-label disagreements, "
        "0 full-label disagreements under the selection reading"
    )


def _hydralazine():
    framework = choice_hub(DeCAF(), "H_2", "z_1", "z_2")
    framework = add_reply(add_reply(add_reply(framework, "y"), "o", "y"), "u", "o")
    framework = hub_gate(framework, "g_1", "y", "H_2", {"z_1": True, "z_2": False})
    return hub_gate(framework, "g_2", "u", "H_2", {"z_1": False, "z_2": True})


@pytest.mark.parametrize(
    ("figure", "discharge", "resolutions", "forks"),
    [
        pytest.param("2b", OUT, 2, {"H_2"}, id="hydralazine"),
        pytest.param("2b-broken-cuff", UNDEC, 2, {"H_2"}, id="broken-cuff"),
        pytest.param("3", OUT, 3, {"H_3"}, id="analgesia"),
    ],
)
def test_reconvergent_paper_figures(figure, discharge, resolutions, forks):
    framework = analgesia_framework() if figure == "3" else _hydralazine()
    if figure == "2b-broken-cuff":
        framework = add_reply(framework, "broken cuff", "o")
    base = evaluate(framework)
    assert not is_read_once(framework, base)
    assert compute_fork_set(framework, base) == forks
    internal, selection, count = _joint_consensus(framework)
    assert (
        internal == evaluate_oracle(framework).labels == evaluate_conditioned(framework).labels
    )
    assert selection["y"] is discharge and count == resolutions
    _check_preferred(framework, selection, figure, check_direct=True)


def _mixed_sample(rng, *, reconvergent, choice_count):
    framework = add_dependency(DeCAF(), "D1", "d1", "fact")
    framework = add_dependency(framework, "D2", "d2", "fact")
    framework = add_dependency(framework, "R", "r1", "fact")
    framework = add_rival(framework, "R", "r2", False, exhaustiveness_id="eps_R")
    if rng.random() < 0.7:
        target = rng.choice(("d1", "d2", "r1", "r2"))
        framework = add_reply(framework, "challenge_fact", target, mutual=rng.random() < 0.65)

    hubs = tuple(f"H{i}" for i in range(1, choice_count + 1))
    options = {hub: (f"{hub}_a", f"{hub}_b") for hub in hubs}
    for hub in hubs:
        framework = choice_hub(framework, hub, *options[hub])
    framework = add_reply(framework, "rebut_choice", rng.choice(options["H1"]), mutual=True)
    if choice_count > 1 and rng.random() < 0.3:
        framework = add_reply(framework, "rebut_last", options[hubs[-1]][0], mutual=True)

    framework = add_reply(framework, "emit_result", reliances=("R", rng.choice(("D1", "D2"))))
    framework = add_reply(framework, "y")
    value_source = rng.choice(("D1", "D2", "R"))
    if not reconvergent and value_source == "R" and rng.random() < 0.5:
        dep_target = options["H1"][0]
    else:
        dep_target = "dep_result"
        framework = add_reply(framework, dep_target)
    framework = add_gate(
        framework,
        "dep",
        dep_target,
        rng.choice(("attack", "reliance")),
        Gate("dep", rng.choice(BOOLEAN_DEPENDENCIES), dependencies=("D1", "D2")),
    )

    dynamic_target = options["H2"][0] if not reconvergent and choice_count == 2 else "y"
    framework = hub_gate(
        framework,
        "dynamic",
        dynamic_target,
        "H1",
        {rng.choice(options["H1"]): value_source},
        reliance=rng.random() < 0.5,
        template=rng.choice((HubTemplate.ALL, HubTemplate.ABSENCE_V)),
    )

    final_target = "y"
    if reconvergent:
        framework = add_reply(add_reply(framework, "o", "y"), "u", "o")
        final_target = "u"
        for current, successor in pairwise(hubs):
            values = dict(zip(options[current], (True, False), strict=True))
            framework = hub_gate(
                framework,
                f"next_{current}",
                options[successor][0],
                current,
                values,
                reliance=rng.random() < 0.5,
            )
        if rng.random() < 0.5:
            values = dict(zip(options["H1"], (False, True), strict=True))
            framework = hub_gate(
                framework,
                "cross",
                "o",
                "H1",
                values,
                reliance=rng.random() < 0.5,
                template=rng.choice(TEMPLATES),
            )
    if choice_count > 1:
        values = dict(zip(options[hubs[-1]], (True, False), strict=True))
        framework = hub_gate(
            framework,
            "last",
            final_target,
            hubs[-1],
            values,
            reliance=rng.random() < 0.5,
            template=rng.choice(TEMPLATES),
        )
    return framework


@pytest.mark.parametrize(
    ("reconvergent", "seed", "count"),
    [
        pytest.param(False, 3101, 500, id="read-once-fast"),
        pytest.param(False, 3102, 1500, marks=pytest.mark.slow, id="read-once-full"),
        pytest.param(True, 3201, 300, id="reconvergent-fast"),
        pytest.param(True, 3202, 1000, marks=pytest.mark.slow, id="reconvergent-full"),
    ],
)
def test_seeded_extended_remark2_probe(reconvergent, seed, count):
    rng = random.Random(seed)
    stats = Counter()
    gates, values, labels = set(), set(), set()
    wanted_counts = {2, 3} if reconvergent else {1, 2}
    for index in range(count):
        choice_count = min(wanted_counts) + index % 2
        framework = _mixed_sample(rng, reconvergent=reconvergent, choice_count=choice_count)
        base = evaluate(framework)
        assert is_read_once(framework, base) is (not reconvergent), (seed, index, framework)
        if reconvergent:
            assert "H1" in compute_fork_set(framework, base)
        assert sum(not hub.is_dependency for hub in framework.hubs) == choice_count
        assert sum(hub.is_one_hub for hub in framework.hubs) == 2
        assert any(hub.is_dependency and len(hub.options) == 2 for hub in framework.hubs)
        assert any(edge.mutual for edge in framework.attacks)

        by_id = {hub.id: hub for hub in framework.hubs}
        dynamic = next(gate for gate in framework.gates if gate.id == "dynamic")
        assert set(by_id[dynamic.source_hub].options) - dynamic.beta.keys()
        values.update(dynamic.beta.values())
        gates.update(gate.template for gate in framework.gates)
        internal, selection, resolutions = _joint_consensus(framework)
        labels.update(selection.values())
        reference = evaluate_conditioned(framework) if reconvergent else base
        assert internal == reference.labels, (seed, index, framework)
        _check_preferred(framework, selection, (seed, index), check_direct=index < 2)
        stats[choice_count] += 1
        stats["resolutions"] += resolutions
        stats["max_resolutions"] = max(stats["max_resolutions"], resolutions)

    assert set(BOOLEAN_DEPENDENCIES) | set(TEMPLATES) <= gates
    assert values == {"D1", "D2", "R"}
    assert all(stats[size] for size in wanted_counts) and labels == set(Label)
    topology = "reconvergent" if reconvergent else "read-once"
    print(
        f"Remark 2 {topology} seed={seed}: {count} graphs, {stats['resolutions']} joint resolutions, "
        f"max {stats['max_resolutions']}, 0 full-label disagreements"
    )
