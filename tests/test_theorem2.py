"""Differential verification of conditioned and unconditioned labels against Definition 8."""

import random
from collections import Counter
from itertools import combinations
from math import prod

import pytest

from decaf import (
    DeCAF,
    DependencyTemplate,
    Gate,
    HubTemplate,
    Label,
    add_dependency,
    add_gate,
    add_option,
    add_reply,
    add_rival,
    compute_fork_set,
    compute_min_conditioning_set,
    evaluate,
    evaluate_conditioned,
    evaluate_oracle,
    is_conditioning_set,
    is_read_once,
)

HUB_TEMPLATES = (
    HubTemplate.ALL,
    HubTemplate.PRESENCE,
    HubTemplate.ABSENCE,
    HubTemplate.ABSENCE_V,
)


def _sample(rng, index):
    framework = DeCAF()
    for i in range(3):
        framework = add_dependency(framework, f"D{i}", f"d{i}", "fact")
        if rng.random() < 0.45:
            framework = add_reply(framework, f"test{i}", f"d{i}", mutual=rng.random() < 0.55)
    framework = add_dependency(framework, "R", "r0", "fact")
    framework = add_rival(framework, "R", "r1", rng.random() < 0.4, exhaustiveness_id="er")
    if rng.random() < 0.18:
        framework = add_rival(framework, "R", "r2", rng.random() < 0.5)

    for root in ("y", "z"):
        framework = add_reply(framework, root)
    framework = add_reply(framework, "o", "y", reliances=("R",) if index % 3 == 0 else ())
    framework = add_reply(framework, "u", "o", reliances=("R",) if rng.random() < 0.35 else ())
    if rng.random() < 0.12:
        framework = add_reply(framework, "challenge_er", "er", mutual=rng.random() < 0.3)

    for hub, letter in (("P", "p"), ("Q", "q")):
        option_count = rng.choices((1, 2, 3), weights=(1, 7, 2))[0]
        for i in range(option_count):
            framework = add_option(
                framework,
                hub,
                f"{letter}{i}",
                hub_type="choice",
                exhaustiveness_id=f"e{letter}" if i == 1 else None,
            )
        if option_count >= 2 and rng.random() < 0.3:
            framework = add_reply(
                framework, f"challenge_e{letter}", f"e{letter}", mutual=rng.random() < 0.5
            )
        if rng.random() < 0.35:
            arg = f"{letter}{rng.randrange(option_count)}"
            framework = add_reply(framework, f"r{letter}", arg, mutual=rng.random() < 0.45)
    template = rng.choice(tuple(DependencyTemplate))
    inputs = ("D0", "D1") if rng.random() < 0.25 else ("D0", "D1", "D2")
    target = "d2" if len(inputs) == 2 and rng.random() < 0.5 else rng.choice(("y", "z", "u"))
    threshold = None
    weights = {}
    if template is DependencyTemplate.AT_LEAST:
        threshold = rng.randint(0, len(inputs) + 1)
    if template is DependencyTemplate.WSUM:
        weights = {arg: rng.choice((0, 0.5, 1, 1.5, 2)) for arg in inputs}
        threshold = rng.choice((0, 0.5, 1.5, 3))
    framework = add_gate(
        framework,
        "dep",
        target,
        rng.choice(("attack", "reliance")),
        Gate("dep", template, dependencies=inputs, weights=weights, threshold=threshold),
    )

    def hub_gate(name, source, target, *, clean=False):
        options = next(hub.options for hub in framework.hubs if hub.id == source)
        annotations = (False, True) if clean else (False, True, "D0", "D2", "R")
        beta = {arg: rng.choice(annotations) for arg in options if clean or rng.random() < 0.78}
        return add_gate(
            framework,
            name,
            target,
            rng.choice(("attack", "reliance")),
            Gate(name, rng.choice(HUB_TEMPLATES), source, beta),
        )

    if index % 4 == 0:
        # Independent source cones give frequent read-once samples.
        framework = hub_gate("g0", "P", "y", clean=True)
        framework = hub_gate("g1", "Q", "z", clean=True)
    else:
        framework = hub_gate("g0", "P", "q0")
        framework = hub_gate("g1", "P", "y")
        framework = hub_gate("g2", "Q", "u")
        if rng.random() < 0.35:
            framework = hub_gate("g3", "R", rng.choice(("z", "o")))
        if rng.random() < 0.25:
            framework = add_reply(framework, "cq", "g1")
    return framework


def _sound(result, oracle, context):
    for arg, label in result.labels.items():
        assert label is Label.UNDEC or label is oracle.labels[arg], (
            context,
            arg,
            label,
            oracle.labels[arg],
        )


def _check_budget(framework, oracle, uncapped, selected, limit, context):
    capped = evaluate_conditioned(framework, selected, max_worlds=limit)
    _sound(capped, oracle, (context, selected, limit))
    assert capped.world_count <= limit and capped.conditioning_set <= selected
    assert capped.budget_exhausted == (capped.conditioning_set != selected)
    expected = (
        evaluate_conditioned(framework, capped.conditioning_set)
        if capped.budget_exhausted
        else uncapped
    )
    assert capped.labels == expected.labels
    return capped.budget_exhausted


def _check_min_conditioning_set(framework, base, oracle, forks, context):
    k_star = compute_min_conditioning_set(framework, base)
    assert k_star <= forks, (context, k_star, forks)
    assert is_conditioning_set(framework, base, k_star), (context, k_star)
    assert evaluate_conditioned(framework, k_star).labels == oracle.labels, (context, k_star)
    return k_star


@pytest.mark.parametrize(
    ("seed", "count"),
    [
        pytest.param(2001, 480, id="fast"),
        pytest.param(2002, 5100, marks=pytest.mark.slow, id="full"),
    ],
)
def test_theorem2(seed, count):
    rng = random.Random(seed)
    stats = Counter()
    templates = set()
    attacked_exhaustiveness = Counter()
    for i in range(count):
        framework = _sample(rng, i)
        oracle = evaluate_oracle(framework)
        stats["max_resolutions"] = max(stats["max_resolutions"], oracle.resolution_count)
        stats["resolutions"] += oracle.resolution_count
        templates.update(gate.template for gate in framework.gates)
        base = evaluate(framework)
        _sound(base, oracle, (seed, i, "baseline"))
        forks = compute_fork_set(framework, base)
        assert is_conditioning_set(framework, base, forks), (seed, i, forks)
        k_star = _check_min_conditioning_set(framework, base, oracle, forks, (seed, i))
        exact = evaluate_conditioned(framework)
        assert exact.conditioning_set == k_star
        assert exact.labels == oracle.labels, (seed, i, k_star, framework)
        assert evaluate_conditioned(framework, forks).labels == oracle.labels, (
            seed,
            i,
            forks,
            framework,
        )
        stats["strict_savings"] += k_star < forks
        if is_read_once(framework, base):
            stats["read_once"] += 1
            assert base.labels == oracle.labels, (seed, i, framework)

        hubs = tuple(hub.id for hub in framework.hubs)
        arbitrary = frozenset(
            hub for hub in hubs if rng.random() < rng.choice((0.25, 0.6, 0.8))
        )
        for hub, epsilon in (("P", "ep"), ("Q", "eq")):
            label = base.labels.get(epsilon)
            state = base.hub_states[hub]
            if hub in arbitrary and state.clean and label in (Label.OUT, Label.UNDEC):
                assert None in state.worlds
                attacked_exhaustiveness[hub, label] += 1
        tested = evaluate_conditioned(framework, arbitrary)
        _sound(tested, oracle, (seed, i, arbitrary))
        stats["budget_fallbacks"] += _check_budget(
            framework, oracle, tested, arbitrary, rng.randint(0, 7), (seed, i)
        )

        for random_set in [
            arbitrary,
            *(forks | {hub for hub in hubs if rng.random() < 0.4} for _ in range(2)),
        ]:
            if is_conditioning_set(framework, base, random_set):
                assert k_star <= random_set, (seed, i, k_star, random_set)
                stats["valid_sets"] += 1
                stats["valid_alternatives"] += random_set != forks
                assert evaluate_conditioned(framework, random_set).labels == oracle.labels, (
                    seed,
                    i,
                    random_set,
                )
            else:
                stats["invalid_sets"] += 1
    assert templates == set(HUB_TEMPLATES) | set(DependencyTemplate)
    assert all(
        stats[key]
        for key in ("read_once", "valid_alternatives", "invalid_sets", "budget_fallbacks")
    )
    assert all(
        attacked_exhaustiveness[hub, label]
        for hub in ("P", "Q")
        for label in (Label.OUT, Label.UNDEC)
    )
    print(
        f"Theorem 2 seed={seed}: {count} graphs, {stats['resolutions']} joint resolutions, "
        f"max {stats['max_resolutions']}, {stats['read_once']} read-once, "
        f"{stats['valid_alternatives']} valid alternatives, {stats['budget_fallbacks']} budget fallbacks, "
        f"{sum(attacked_exhaustiveness.values())} conditioned P/Q hubs with attacked exhaustiveness, "
        f"{stats['valid_sets']} valid sets checked for containment, "
        f"{stats['strict_savings']} graphs with strict savings over K_fork, "
        "0 discrepancies"
    )


def _chained_sample(rng):
    framework = DeCAF()
    options = {}
    for hub in ("H1", "H2", "H3"):
        options[hub] = tuple(f"{hub}_{i}" for i in range(rng.randint(2, 3)))
        epsilon = f"e_{hub}"
        for i, arg in enumerate(options[hub]):
            framework = add_option(
                framework,
                hub,
                arg,
                hub_type="choice",
                exhaustiveness_id=epsilon if i == 1 else None,
            )
        challenge = rng.choice((None, False, True))
        if challenge is not None:
            framework = add_reply(framework, f"challenge_{hub}", epsilon, mutual=challenge)

    framework = add_reply(add_reply(add_reply(framework, "y"), "o", "y"), "u", "o")
    feeds = [
        ("H1", options["H2"][0]),
        ("H2", options["H3"][0]),
        ("H3", "y"),
        ("H1", options["H3"][0]),
        ("H1", "u"),
    ]
    if rng.random() < 0.5:
        feeds.append(("H2", "o"))
    for i, (hub, target) in enumerate(feeds):
        values = [True, False, *rng.choices((True, False), k=len(options[hub]) - 2)]
        rng.shuffle(values)
        gate = Gate(
            f"g{i}",
            rng.choice((HubTemplate.ALL, HubTemplate.ABSENCE_V)),
            hub,
            dict(zip(options[hub], values, strict=True)),
        )
        framework = add_gate(
            framework, gate.id, target, rng.choice(("attack", "reliance")), gate
        )
    return framework


def test_three_hub_chained_reconvergence():
    seed, count = 2003, 120
    rng = random.Random(seed)
    hub_ids = ("H1", "H2", "H3")
    subsets = [frozenset(group) for size in range(4) for group in combinations(hub_ids, size)]
    stats = Counter()
    exhaustiveness = {hub: set() for hub in hub_ids}
    for i in range(count):
        framework = _chained_sample(rng)
        base = evaluate(framework)
        oracle = evaluate_oracle(framework)
        _sound(base, oracle, (seed, i, "baseline"))
        stats["resolutions"] += oracle.resolution_count
        stats["max_resolutions"] = max(stats["max_resolutions"], oracle.resolution_count)
        for hub in hub_ids:
            label = base.labels[f"e_{hub}"]
            exhaustiveness[hub].add(label)
            assert base.hub_states[hub].clean
            assert (None in base.hub_states[hub].worlds) == (label is not Label.IN)

        forks = compute_fork_set(framework, base)
        assert forks in ({"H1"}, {"H1", "H2"}), (seed, i, forks)
        stats["two_forks"] += len(forks) == 2
        assert is_conditioning_set(framework, base, forks), (seed, i, forks)
        k_star = _check_min_conditioning_set(framework, base, oracle, forks, (seed, i))
        exact = evaluate_conditioned(framework)
        assert exact.conditioning_set == k_star
        assert exact.labels == oracle.labels, (seed, i, framework)
        stats["strict_savings"] += k_star < forks
        stats["baseline_imprecise"] += base.labels != oracle.labels

        for selected in subsets:
            tested = evaluate_conditioned(framework, selected)
            _sound(tested, oracle, (seed, i, selected))
            if is_conditioning_set(framework, base, selected):
                assert k_star <= selected, (seed, i, k_star, selected)
                stats["valid_sets"] += 1
            stats["budget_fallbacks"] += _check_budget(
                framework, oracle, tested, selected, rng.randint(0, 7), (seed, i)
            )
            if len(selected) == len(hub_ids):
                baseline_worlds = prod(len(base.hub_states[hub].worlds) for hub in hub_ids)
                stats["pruned_worlds"] += tested.world_count < baseline_worlds

    assert all(labels == set(Label) for labels in exhaustiveness.values())
    assert 0 < stats["two_forks"] < count
    assert stats["baseline_imprecise"] and stats["pruned_worlds"] and stats["budget_fallbacks"]
    print(
        f"Theorem 2 chain seed={seed}: {count} graphs, {stats['resolutions']} joint resolutions, "
        f"max {stats['max_resolutions']}, {count * len(subsets)} subset and cap checks each, "
        f"{stats['budget_fallbacks']} budget fallbacks, "
        f"{stats['valid_sets']} valid sets checked for containment, "
        f"{stats['strict_savings']} graphs with strict savings over K_fork, 0 discrepancies"
    )


def test_pass_budget_is_nested_and_monotone():
    """Verify B1 <= B2 => K(B1) <= K(B2) and monotonic label refinement under pass budgets."""
    # Case 1: heterogeneous overlapping widths (H1:3, H2:3, H3:2) that broke greedy skip-ahead.
    fw1 = add_reply(add_reply(DeCAF(), "y1"), "y2")
    for hub, arity in (("H1", 3), ("H2", 3), ("H3", 2)):
        for j in range(arity):
            fw1 = add_option(
                fw1,
                hub,
                f"{hub}_{j}",
                hub_type="choice",
                exhaustiveness_id=f"e_{hub}" if j == 1 else None,
            )
    for hub, target, arity in (("H1", "y1", 3), ("H2", "y1", 3), ("H1", "y2", 3), ("H3", "y2", 2)):
        for j in range(arity):
            beta = {f"{hub}_{r}": (r == j) for r in range(arity)}
            fw1 = add_gate(
                fw1,
                f"g_{hub}_{target}_{j}",
                target,
                "attack",
                Gate(f"g_{hub}_{target}_{j}", HubTemplate.ALL, hub, beta),
            )

    # Case 2: two disjoint reconvergent cones (ensuring multi-component budgets stay nested).
    fw2 = add_reply(add_reply(DeCAF(), "z1"), "z2")
    for hub, target, arity in (("A", "z1", 3), ("B", "z2", 2)):
        for j in range(arity):
            fw2 = add_option(
                fw2,
                hub,
                f"{hub}_{j}",
                hub_type="choice",
                exhaustiveness_id=f"e_{hub}" if j == 1 else None,
            )
        for j in range(arity):
            beta = {f"{hub}_{r}": (r == j) for r in range(arity)}
            fw2 = add_gate(
                fw2,
                f"g_{hub}_{j}",
                target,
                "attack",
                Gate(f"g_{hub}_{j}", HubTemplate.ALL, hub, beta),
            )

    for fw, max_b in ((fw1, 20), (fw2, 8)):
        prev_k = frozenset()
        prev_labels = evaluate(fw).labels
        for budget in range(max_b + 1):
            res = evaluate_conditioned(fw, max_worlds=budget)
            assert res.world_count <= budget
            assert prev_k <= res.conditioning_set, (budget, prev_k, res.conditioning_set)
            for arg, prev_lbl in prev_labels.items():
                if prev_lbl is not Label.UNDEC:
                    assert res.labels[arg] is prev_lbl, (budget, arg, prev_lbl, res.labels[arg])
            prev_k = res.conditioning_set
            prev_labels = res.labels
        assert prev_labels == evaluate_conditioned(fw).labels
