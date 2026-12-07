"""Seeded differential checks for the 1-Hub flattening theorem."""

import random

import pytest

from decaf import (
    DeCAF,
    DependencyTemplate,
    Gate,
    Label,
    add_dependency,
    add_gate,
    add_reply,
    evaluate,
    evaluate_oracle,
    flatten,
    grounded,
    sceptical_preferred,
    validate,
)

BOOLEAN = (DependencyTemplate.DEP_ALL, DependencyTemplate.DEP_ANY, DependencyTemplate.DEP_NONE)


def _sample(rng):
    framework = DeCAF()
    dependencies = []
    for i in range(rng.randint(2, 5)):
        arg = f"d{i}"
        hub_id = f"H{i}"
        framework = add_dependency(framework, hub_id, arg, "fact")
        if dependencies and rng.random() < 0.4:
            framework = add_reply(framework, f"c{i}", arg, reliances=(f"H{rng.randrange(i)}",))
        elif rng.random() < 0.45:
            framework = add_reply(framework, f"c{i}", arg)
        if i >= 2 and rng.random() < 0.55:
            source = tuple(rng.sample(dependencies, rng.randint(2, i)))
            name = f"derived{i}"
            framework = add_gate(
                framework,
                name,
                arg,
                rng.choice(("attack", "reliance")),
                Gate(name, rng.choice(BOOLEAN), dependencies=source),
            )
        dependencies.append(hub_id)
    live = ["y", "z"]
    for root in live:
        framework = add_reply(framework, root)
    for i in range(rng.randint(2, 7)):
        name = f"r{i}"
        links = tuple(f"H{j}" for j in rng.sample(range(len(dependencies)), rng.randint(0, 2)))
        framework = add_reply(
            framework, name, rng.choice(live), mutual=rng.random() < 0.55, reliances=links
        )
        live.append(name)
    for i in range(rng.randint(1, 3)):
        name = f"g{i}"
        source = tuple(rng.sample(dependencies, rng.randint(2, len(dependencies))))
        framework = add_gate(
            framework,
            name,
            rng.choice(live),
            rng.choice(("attack", "reliance")),
            Gate(name, rng.choice(BOOLEAN), dependencies=source),
        )
        if rng.random() < 0.35:
            framework = add_reply(framework, f"cq{i}", name)
    return framework


def _characteristic_fixpoint(framework):
    attackers = {arg: set() for arg in framework.arguments}
    for attacker, target in framework.attacks:
        attackers[target].add(attacker)
    accepted = set()
    while True:
        next_accepted = {
            arg
            for arg, incoming in attackers.items()
            if all(attackers[attacker] & accepted for attacker in incoming)
        }
        if next_accepted == accepted:
            break
        accepted = next_accepted
    return {
        arg: Label.IN if arg in accepted else Label.OUT if incoming & accepted else Label.UNDEC
        for arg, incoming in attackers.items()
    }


@pytest.mark.parametrize(
    ("seed", "count"),
    [
        pytest.param(1001, 350, id="fast"),
        pytest.param(1002, 1250, marks=pytest.mark.slow, id="full"),
    ],
)
def test_theorem1(seed, count):
    rng = random.Random(seed)
    coverage = set()
    max_resolutions = 0
    total_resolutions = 0
    for i in range(count):
        framework = _sample(rng)
        graph = validate(framework)
        assert all(
            ("tree", graph.tree_of[edge.source]) not in graph.dependency_side
            for edge in framework.attacks
            if edge.mutual
        )
        flat = flatten(framework)
        labels = grounded(flat)
        assert labels == _characteristic_fixpoint(flat) == sceptical_preferred(flat), (seed, i)
        projection = {arg: labels[arg] for arg in framework.arguments}
        strict = evaluate_oracle(framework)
        assert strict.resolution_count == 2 ** (
            sum(edge.mutual for edge in framework.attacks) // 2
        )
        assert projection == strict.labels == evaluate(framework).labels, (seed, i, framework)
        max_resolutions = max(max_resolutions, strict.resolution_count)
        total_resolutions += strict.resolution_count
        coverage.update(gate.template for gate in framework.gates)
    assert coverage == set(BOOLEAN)
    print(
        f"Theorem 1 seed={seed}: {count} graphs, {total_resolutions} strict resolutions, "
        f"max {max_resolutions}, 0 discrepancies"
    )
