"""Differential and structural regression tests for IncrementalEvaluator."""

from __future__ import annotations

import random
import sys
from pathlib import Path

import pytest

from decaf import (
    DeCAF,
    DependencyTemplate,
    Gate,
    HubTemplate,
    IncrementalEvaluator,
    Label,
    MoveError,
    MoveEvent,
    evaluate_conditioned,
)

BENCH_DIR = Path(__file__).resolve().parent.parent / "benchmarks"
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

from clinical_scenarios import all_clinical_scenario_histories  # noqa: E402


def _assert_matches_stateless(
    inc: IncrementalEvaluator, *, max_worlds: int | None = None
) -> None:
    got = inc.result()
    expected = evaluate_conditioned(inc.framework, max_worlds=max_worlds)
    assert dict(got.labels) == dict(expected.labels)
    assert dict(got.display_labels) == dict(expected.display_labels)
    assert dict(got.emitter_labels) == dict(expected.emitter_labels)
    assert dict(got.template_values) == dict(expected.template_values)
    assert dict(got.hub_states) == dict(expected.hub_states)
    assert got.conditioning_set == expected.conditioning_set
    assert got.world_count == expected.world_count
    assert got.budget_exhausted == expected.budget_exhausted
    assert got.budget_undec == expected.budget_undec


def test_mandatory_reset_and_exit_stopping():
    """Port Contend's 5-move clearing-and-stopping trace inside an extended reply tree."""
    inc = IncrementalEvaluator()

    u1 = inc.add_reply("P")
    assert u1.clusters_visited == 1 and u1.macro_vertices_visited == 0
    _assert_matches_stateless(inc)

    u2 = inc.add_reply("A", "P")
    assert u2.clusters_visited == 2 and inc.result().labels["P"] is Label.OUT
    _assert_matches_stateless(inc)

    # Move 3: mutual rebut A <-> B turns A, B, P UNDEC (requires mandatory reset!)
    u3 = inc.add_reply("B", "A", mutual=True)
    assert u3.clusters_visited == 2
    assert inc.result().labels == {"P": Label.UNDEC, "A": Label.UNDEC, "B": Label.UNDEC}
    _assert_matches_stateless(inc)

    # Move 4: X -> A makes A OUT, B IN, P IN
    u4 = inc.add_reply("X", "A")
    assert u4.clusters_visited == 3
    assert inc.result().labels["P"] is Label.IN and inc.result().labels["B"] is Label.IN
    _assert_matches_stateless(inc)

    # Move 5: Z -> B turns B OUT, but exit member A stays OUT -> stops before {P}!
    u5 = inc.add_reply("Z", "B")
    assert u5.clusters_visited == 2
    assert "P" not in u5.changed_labels
    assert inc.result().labels["B"] is Label.OUT and inc.result().labels["P"] is Label.IN
    _assert_matches_stateless(inc)


def test_tier1_zero_macro_work_on_local_replies():
    """Ordinary replies not altering a hub member do zero macro-DAG or K_min work."""
    inc = IncrementalEvaluator()
    inc.add_dependency("D", "d", "fact_claim")
    inc.add_reply("root")
    inc.add_reply("m", "root", reliances=("D",))
    inc.add_reply("c1", "m")
    _assert_matches_stateless(inc)

    # Reply deep inside root's tree (outside Cone(K_min)): 0 macro vertices, 0 K_min recompute
    u = inc.add_reply("c2", "c1")
    assert u.macro_vertices_visited == 0
    assert not u.k_min_recomputed
    assert u.components_reswept == 0
    assert u.worlds_evaluated == 0
    _assert_matches_stateless(inc)

    # Reply on dependency tree whose exit doesn't flip `d` (d already OUT from r1 -> d)
    inc.add_reply("r1", "d")
    _assert_matches_stateless(inc)
    u_noop = inc.add_reply("r2", "d")
    assert u_noop.macro_vertices_visited == 0
    assert not u_noop.k_min_recomputed
    _assert_matches_stateless(inc)


def test_tier3_kmin_add_and_drop_on_domain_crossing():
    """Defeating and reinstating an option dynamically removes and restores a hub in K_min."""
    inc = IncrementalEvaluator()
    inc.add_reply("y")
    inc.add_reply("o", "y")
    inc.add_reply("u", "o")
    inc.add_option("H", "x1", hub_type="action")
    inc.add_option("H", "x2", exhaustiveness_id="eH")
    inc.add_gate("g1", "y", "attack", Gate("g1", HubTemplate.ALL, "H", {"x1": True, "x2": False}))
    inc.add_gate("g2", "u", "attack", Gate("g2", HubTemplate.ALL, "H", {"x1": False, "x2": True}))
    assert inc.result().conditioning_set == frozenset({"H"})
    assert inc.result().labels["y"] is Label.OUT
    _assert_matches_stateless(inc)

    # Defeat x2 -> |W(H)| drops 2 -> 1 -> H drops out of K_min!
    u_drop = inc.add_reply("defeat_x2", "x2")
    assert u_drop.k_min_recomputed
    assert inc.result().conditioning_set == frozenset()
    assert inc.result().labels["y"] is Label.OUT
    _assert_matches_stateless(inc)

    # Rebut defeat_x2 -> |W(H)| grows 1 -> 2 -> H re-enters K_min!
    u_restore = inc.add_reply("rebut_defeat", "defeat_x2")
    assert u_restore.k_min_recomputed
    assert inc.result().conditioning_set == frozenset({"H"})
    assert inc.result().labels["y"] is Label.OUT
    _assert_matches_stateless(inc)


def test_all_clinical_histories_exact_match():
    """Replay all 183 clinical moves via IncrementalEvaluator and match stateless at every step."""
    total_moves = 0
    for sc, steps in all_clinical_scenario_histories():
        inc = IncrementalEvaluator()
        for step in steps:
            total_moves += 1
            # Re-derive the move by replaying onto inc via the diff between before/after
            # (or directly hydrating via MoveEvent built from RecordedMove)
            inc_next = _replay_recorded_step(inc, step.move_kind, step.before, step.after)
            assert inc_next.framework == step.after, (sc.name, total_moves)
            _assert_matches_stateless(inc_next)
    assert total_moves == 183


def _replay_recorded_step(
    inc: IncrementalEvaluator, kind: str, before: DeCAF, after: DeCAF
) -> IncrementalEvaluator:
    new_args = after.arguments - before.arguments
    if kind == "dependency":
        new_hub = after.hubs[-1]
        inc.add_dependency(new_hub.id, new_hub.options[0], new_hub.hub_type)
        return inc
    if kind == "option":
        if len(after.hubs) > len(before.hubs):
            new_hub = after.hubs[-1]
            inc.add_option(new_hub.id, new_hub.options[0], hub_type=new_hub.hub_type)
        else:
            old_by_id = {h.id: h for h in before.hubs}
            changed = next(h for h in after.hubs if h != old_by_id[h.id])
            old_h = old_by_id[changed.id]
            eps = changed.exhaustiveness if old_h.exhaustiveness is None else None
            inc.add_option(changed.id, changed.options[-1], exhaustiveness_id=eps)
        return inc
    if kind == "rival":
        old_by_id = {h.id: h for h in before.hubs}
        changed = next(h for h in after.hubs if h != old_by_id[h.id])
        old_h = old_by_id[changed.id]
        opt = changed.options[-1]
        eps = changed.exhaustiveness if old_h.exhaustiveness is None else None
        assert changed.beta is not None
        inc.add_rival(changed.id, opt, changed.beta[opt], exhaustiveness_id=eps)
        return inc
    if kind == "gate":
        spec = after.gates[-1]
        if len(after.attacks) > len(before.attacks):
            edge = after.attacks[-1]
            inc.add_gate(spec.id, edge.target, "attack", spec)
        else:
            rel = after.reliances[-1]
            inc.add_gate(spec.id, rel.target, "reliance", spec)
        return inc
    if kind == "reply":
        (arg_id,) = new_args
        new_attacks = after.attacks[len(before.attacks) :]
        target_id = new_attacks[0].target if new_attacks else None
        mutual = new_attacks[0].mutual if new_attacks else False
        new_rels = tuple(r.source for r in after.reliances[len(before.reliances) :])
        inc.add_reply(arg_id, target_id, mutual=mutual, reliances=new_rels)
        return inc
    raise AssertionError(f"unexpected recorded move kind: {kind}")


def test_rejected_move_leaves_state_unchanged():
    """Rejected moves must raise MoveError and leave IncrementalEvaluator completely untouched."""
    inc = IncrementalEvaluator()
    inc.add_dependency("D", "d", "fact_claim")
    inc.add_option("H", "x1", hub_type="action")
    inc.add_option("H", "x2", exhaustiveness_id="eH")
    inc.add_reply("y")
    inc.add_gate("g", "y", "attack", Gate("g", HubTemplate.PRESENCE, "H"))
    snap_fw = inc.framework
    snap_res = inc.result()

    # Duplicate arg id
    with pytest.raises(MoveError):
        inc.add_reply("y")
    # Mutual reply onto a gate
    with pytest.raises(MoveError):
        inc.add_reply("bad_m", "g", mutual=True)
    # Border violation: Reply-Forest-Side hub gate targeting Dependency Side
    with pytest.raises(MoveError):
        inc.add_gate("bad_g", "d", "attack", Gate("bad_g", HubTemplate.PRESENCE, "H"))
    # Cycle in macro-graph via gate
    inc.add_gate("g_ok", "x1", "attack", Gate("g_ok", HubTemplate.PRESENCE, "D"))
    snap_fw = inc.framework
    snap_res = inc.result()
    with pytest.raises(MoveError):
        inc.add_gate("bad_cyc", "x2", "attack", Gate("bad_cyc", HubTemplate.PRESENCE, "H"))

    assert inc.framework == snap_fw
    assert inc.result() == snap_res
    _assert_matches_stateless(inc)


@pytest.mark.parametrize("max_worlds", [None, 2, 4])
def test_seeded_random_move_histories_differential(max_worlds: int | None):
    """Differentially test 40 seeded random append-only histories across all 6 move types."""
    rng = random.Random(202606)
    for trial in range(40):
        inc = IncrementalEvaluator(max_worlds=max_worlds)
        # Seed 2 dependency hubs (1-Hub + rival hub), 2 choice hubs, 2 root decisions
        inc.add_dependency("D0", "d0", "fact")
        inc.add_dependency("D1", "d1", "fact")
        inc.add_rival("D1", "d1_r", rng.choice((True, False)), exhaustiveness_id="eD1")
        inc.add_option("H0", "h0_0", hub_type="action")
        inc.add_option("H0", "h0_1", exhaustiveness_id="eH0")
        inc.add_option("H1", "h1_0", hub_type="action")
        inc.add_option("H1", "h1_1", exhaustiveness_id="eH1")
        inc.add_reply("y0")
        inc.add_reply("y1")
        _assert_matches_stateless(inc, max_worlds=max_worlds)

        # Add a few gates (hub + dependency, including unannotated options for Annotate)
        unannotated: list[tuple[str, str]] = []
        inc.add_gate(
            "g_dep",
            rng.choice(("y0", "y1")),
            rng.choice(("attack", "reliance")),
            Gate(
                "g_dep",
                rng.choice(
                    (
                        DependencyTemplate.DEP_ALL,
                        DependencyTemplate.DEP_ANY,
                        DependencyTemplate.DEP_NONE,
                    )
                ),
                dependencies=("D0", "D1"),
            ),
        )
        _assert_matches_stateless(inc, max_worlds=max_worlds)

        for gi, (src, tgt) in enumerate(
            (("H0", "h1_0"), ("H0", "y0"), ("H1", "y0"), ("H1", "y1"))
        ):
            opts = next(h.options for h in inc.framework.hubs if h.id == src)
            beta: dict[str, str | bool] = {}
            for opt in opts:
                if rng.random() < 0.65:
                    beta[opt] = rng.choice((True, False, "D0", "D1"))
                else:
                    unannotated.append((f"gh{gi}", opt))
            inc.add_gate(
                f"gh{gi}",
                tgt,
                rng.choice(("attack", "reliance")),
                Gate(f"gh{gi}", rng.choice((HubTemplate.ALL, HubTemplate.ABSENCE_V)), src, beta),
            )
            _assert_matches_stateless(inc, max_worlds=max_worlds)

        # Execute 20 random follow-up moves: replies, mutual rebuts, reliances, annotate, rival, option
        for step in range(20):
            roll = rng.random()
            if roll < 0.15 and unannotated:
                gid, oid = unannotated.pop(rng.randrange(len(unannotated)))
                val = rng.choice((True, False, "D0", "D1"))
                inc.annotate_gate(gid, oid, val)
            elif roll < 0.25:
                inc.add_option("H1", f"h1_extra_{trial}_{step}")
            elif roll < 0.35:
                inc.add_rival("D0", f"d0_r_{trial}_{step}", rng.choice((True, False)))
            else:
                gates = {g.id for g in inc.framework.gates}
                target = rng.choice(sorted(inc.framework.arguments))
                mutual = (target not in gates) and (rng.random() < 0.35)
                rels: tuple[str, ...] = ()
                # Only add reliances on Reply-Forest-Side targets to preserve border law
                if target not in ("d0", "d1", "d1_r", "eD1") and not target.startswith("d0_r_") and rng.random() < 0.2:
                    rels = (rng.choice(("D0", "D1")),)
                try:
                    inc.apply_move(
                        MoveEvent(
                            "reply",
                            f"r_{trial}_{step}",
                            target_id=target,
                            mutual=mutual,
                            reliances=rels,
                        )
                    )
                except MoveError:
                    pass
            _assert_matches_stateless(inc, max_worlds=max_worlds)
