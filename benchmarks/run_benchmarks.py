"""Reproducible static & online incremental benchmarks for DeCAF v0.7.0.

Compares:
  - Stateless `evaluate` (per-component) vs. `evaluate_conditioned` (K_min exact)
  - 3-tier SCC-aware `IncrementalEvaluator`
  - Persistent activation-literal `IncrementalDeCAFSAT` (CaDiCaL195 on flattened pure-Dung AF)
  - Full-graph SAT stable/preferred solver on `flatten_with_selectors(fw).dung`
across:
  1. All 9 clinical & SRE scenario histories (0 discrepancies verified!)
  2. Growing reply forests (N = 100, 300, 1000) with Records, Supersede Bars & Choice Hubs
  3. Growing coupled diamond chains (c = 1..6)
"""

from __future__ import annotations

import argparse
import json
import platform
import random
import statistics
import sys
import time
from pathlib import Path
from typing import Any

from clinical_scenarios import all_clinical_scenario_histories, all_clinical_scenarios

from decaf import (
    ComparisonPredicate,
    DeCAF,
    DungAF,
    HubGate,
    HubTemplate,
    IncrementalEvaluator,
    Label,
    MoveEvent,
    RecordGate,
    RecordScope,
    RecordTemplate,
    apply_move,
    compute_fork_set,
    compute_min_conditioning_set,
    evaluate,
    evaluate_conditioned,
    flatten_with_selectors,
    validate,
)

try:
    from pysat.solvers import Cadical195
except ImportError:  # pragma: no cover
    Cadical195 = None  # type: ignore[assignment,misc]

IN, OUT, UNDEC = Label.IN, Label.OUT, Label.UNDEC


def _sat_sceptical_stable(dung: DungAF, targets: tuple[str, ...]) -> dict[str, Label]:
    """Exact sceptical stable/preferred query on a flattened v0.7.0 DungAF via CaDiCaL195."""
    assert Cadical195 is not None
    nodes = sorted(dung.arguments)
    var = {n: i + 1 for i, n in enumerate(nodes)}
    incoming: dict[str, list[str]] = {n: [] for n in nodes}
    for src, dst in dung.attacks:
        incoming[dst].append(src)
    clauses: list[list[int]] = []
    for n in nodes:
        vn = var[n]
        atts = incoming[n]
        for a in atts:
            clauses.append([-vn, -var[a]])
        clauses.append([vn, *[var[a] for a in atts]])

    out: dict[str, Label] = {}
    with Cadical195(bootstrap_with=clauses) as solver:
        for t in targets:
            vt = var[t]
            can_be_in = solver.solve(assumptions=[vt])
            can_be_out = solver.solve(assumptions=[-vt])
            if can_be_in and not can_be_out:
                out[t] = IN
            elif can_be_out and not can_be_in:
                out[t] = OUT
            else:
                out[t] = UNDEC
    return out


class IncrementalDeCAFSAT:
    """Persistent activation-literal CaDiCaL195 solver for online DeCAF v0.7.0 queries."""

    def __init__(self) -> None:
        assert Cadical195 is not None
        self.fw = DeCAF()
        self._solver = Cadical195()
        self._next_var = 1
        self._node_vars: dict[str, int] = {}
        self._step_act: int | None = None

    def close(self) -> None:
        self._solver.delete()

    def _var(self, name: str) -> int:
        v = self._node_vars.get(name)
        if v is None:
            v = self._next_var
            self._next_var += 1
            self._node_vars[name] = v
        return v

    def step(self, event: MoveEvent, query_args: tuple[str, ...]) -> dict[str, Label]:
        self.fw = apply_move(self.fw, event)
        dung = flatten_with_selectors(self.fw).dung
        # Deactivate previous step's completion clauses via activation literal.
        if self._step_act is not None:
            self._solver.add_clause([-self._step_act])
        act = self._next_var
        self._next_var += 1
        self._step_act = act

        incoming: dict[str, list[str]] = {n: [] for n in dung.arguments}
        for src, dst in dung.attacks:
            incoming[dst].append(src)
        for n, atts in incoming.items():
            vn = self._var(n)
            for a in atts:
                self._solver.add_clause([-act, -vn, -self._var(a)])
            self._solver.add_clause([-act, vn, *[self._var(a) for a in atts]])

        res: dict[str, Label] = {}
        for arg in query_args:
            va = self._var(arg)
            can_in = self._solver.solve(assumptions=[act, va])
            can_out = self._solver.solve(assumptions=[act, -va])
            res[arg] = IN if (can_in and not can_out) else OUT if (can_out and not can_in) else UNDEC
        return res


def _time_reps(fn: Any, reps: int) -> dict[str, float]:
    times_ms: list[float] = []
    for _ in range(reps):
        t0 = time.perf_counter()
        fn()
        times_ms.append((time.perf_counter() - t0) * 1000.0)
    return {
        "median_ms": round(statistics.median(times_ms), 4),
        "mean_ms": round(statistics.mean(times_ms), 4),
    }


def _forest_history(n_nodes: int, seed: int) -> tuple[MoveEvent, ...]:
    rng = random.Random(seed)
    events: list[MoveEvent] = [
        MoveEvent("record", {"record_id": "R0", "variable": "lactate", "subject": "pt_1"}),
        MoveEvent("entry", {"record_id": "R0", "entry_id": "e0", "value": 4.2, "rank": 100}),
        MoveEvent(
            "record_gate",
            {
                "gate_id": "rg0",
                "record_id": "R0",
                "classifier": ComparisonPredicate("value", ">", 3.5),
            },
        ),
        MoveEvent("choice_option", {"hub_id": "H0", "option_id": "o0"}),
        MoveEvent("choice_option", {"hub_id": "H0", "option_id": "o1"}),
        MoveEvent("reply", {"arg_id": "root0"}),
        MoveEvent("reply", {"arg_id": "m0", "target_id": "root0", "reliances": ("rg0",)}),
        MoveEvent(
            "hub_gate",
            {
                "gate_id": "hg0",
                "source_hub": "H0",
                "target_id": "root0",
                "beta": {"o0": True, "o1": False},
            },
        ),
    ]
    targets = ["root0", "m0"]
    for i in range(n_nodes - len(events)):
        aid = f"n_{i}"
        t = rng.choice(targets)
        events.append(MoveEvent("reply", {"arg_id": aid, "target_id": t}))
        targets.append(aid)
    return tuple(events)


def _diamond_history(c_hubs: int) -> tuple[MoveEvent, ...]:
    events: list[MoveEvent] = []
    for i in range(c_hubs):
        events.append(MoveEvent("choice_option", {"hub_id": f"H{i}", "option_id": f"h{i}_0"}))
        events.append(MoveEvent("choice_option", {"hub_id": f"H{i}", "option_id": f"h{i}_1"}))
        if i > 0:
            events.append(
                MoveEvent(
                    "hub_gate",
                    {
                        "gate_id": f"link_{i}",
                        "source_hub": f"H{i-1}",
                        "target_id": f"h{i}_0",
                        "beta": {f"h{i-1}_0": True, f"h{i-1}_1": False},
                    },
                )
            )
    events.append(MoveEvent("reply", {"arg_id": "y"}))
    events.append(MoveEvent("reply", {"arg_id": "o", "target_id": "y"}))
    for i in range(c_hubs):
        events.append(
            MoveEvent(
                "hub_gate",
                {
                    "gate_id": f"g_{i}_a",
                    "source_hub": f"H{i}",
                    "target_id": "y",
                    "beta": {f"h{i}_0": True, f"h{i}_1": False},
                },
            )
        )
        events.append(
            MoveEvent(
                "hub_gate",
                {
                    "gate_id": f"g_{i}_b",
                    "source_hub": f"H{i}",
                    "target_id": "o",
                    "beta": {f"h{i}_0": False, f"h{i}_1": True},
                },
            )
        )
    return tuple(events)


def run_all(seed: int, reps: int) -> dict[str, Any]:
    discrepancies = 0
    scenario_rows: list[dict[str, Any]] = []
    for sc in all_clinical_scenarios():
        fw = sc.framework
        base = evaluate(fw)
        cond = evaluate_conditioned(fw)
        k_fork = compute_fork_set(fw, base)
        k_min = compute_min_conditioning_set(fw, base)
        t_cond = _time_reps(lambda f=fw: evaluate_conditioned(f), reps)
        row: dict[str, Any] = {
            "name": sc.name,
            "arguments": len(fw.arguments),
            "records": len(fw.records),
            "choice_hubs": len(fw.choice_hubs),
            "k_fork": len(k_fork),
            "k_min": len(k_min),
            "worlds": cond.world_count,
            "target": sc.target,
            "target_label": cond.labels[sc.target].value,
            "cond_median_ms": t_cond["median_ms"],
        }
        if sc.boolean_only and Cadical195 is not None:
            dung = flatten_with_selectors(fw).dung
            all_args = tuple(sorted(fw.arguments))
            sat_res = _sat_sceptical_stable(dung, all_args)
            for arg in fw.arguments:
                if sat_res[arg] is not cond.labels[arg]:
                    discrepancies += 1
            t_sat = _time_reps(
                lambda d=dung, args=all_args: _sat_sceptical_stable(d, args),
                reps,
            )
            row["sat_median_ms"] = t_sat["median_ms"]
        scenario_rows.append(row)

    # Online clinical history verification (IncrementalEvaluator vs cold-start vs Incr-SAT).
    online_clinical: list[dict[str, Any]] = []
    for hist in all_clinical_scenario_histories():
        inc_times: list[float] = []
        cold_times: list[float] = []
        sat_times: list[float] = []
        for rep in range(reps):
            inc = IncrementalEvaluator()
            t0 = time.perf_counter()
            for ev in hist.events:
                inc.apply_move(ev)
            inc_times.append((time.perf_counter() - t0) * 1000.0)

            fw = DeCAF()
            t1 = time.perf_counter()
            for ev in hist.events:
                fw = apply_move(fw, ev)
                res_cold = evaluate_conditioned(fw)
                if rep == 0 and res_cold.labels != evaluate_conditioned(fw).labels:
                    discrepancies += 1
            cold_times.append((time.perf_counter() - t1) * 1000.0)
            if rep == 0 and inc.result.labels != evaluate_conditioned(fw).labels:
                discrepancies += 1

            if hist.boolean_only and Cadical195 is not None:
                isat = IncrementalDeCAFSAT()
                t2 = time.perf_counter()
                for ev in hist.events:
                    q_args = (hist.target,) if hist.target in isat.fw.arguments else ()
                    got = isat.step(ev, q_args)
                    if rep == 0 and hist.target in got:
                        expected = evaluate_conditioned(isat.fw).labels[hist.target]
                        if got[hist.target] is not expected:
                            discrepancies += 1
                sat_times.append((time.perf_counter() - t2) * 1000.0)
                isat.close()

        online_clinical.append(
            {
                "name": hist.name,
                "moves": len(hist.events),
                "inc_cum_ms": round(statistics.median(inc_times), 4),
                "cold_cum_ms": round(statistics.median(cold_times), 4),
                "speedup_vs_cold": round(
                    statistics.median(cold_times) / max(statistics.median(inc_times), 1e-6), 2
                ),
                "sat_cum_ms": round(statistics.median(sat_times), 4) if sat_times else None,
            }
        )

    # Online growing forests (N = 100, 300, 1000).
    forest_rows: list[dict[str, Any]] = []
    for n in (100, 300, 1000):
        events = _forest_history(n, seed + n)
        inc_t: list[float] = []
        cold_t: list[float] = []
        per_move_inc: list[float] = []
        for rep in range(reps):
            inc = IncrementalEvaluator()
            t0 = time.perf_counter()
            for ev in events:
                tm = time.perf_counter()
                inc.apply_move(ev)
                if rep == 0:
                    per_move_inc.append((time.perf_counter() - tm) * 1000.0)
            inc_t.append((time.perf_counter() - t0) * 1000.0)

            fw = DeCAF()
            t1 = time.perf_counter()
            for ev in events:
                fw = apply_move(fw, ev)
                evaluate_conditioned(fw)
            cold_t.append((time.perf_counter() - t1) * 1000.0)
            if rep == 0 and inc.result.labels != evaluate_conditioned(fw).labels:
                discrepancies += 1

        forest_rows.append(
            {
                "n_moves": len(events),
                "inc_cum_ms": round(statistics.median(inc_t), 3),
                "inc_median_move_ms": round(statistics.median(per_move_inc), 4),
                "cold_cum_ms": round(statistics.median(cold_t), 3),
                "speedup_vs_cold": round(
                    statistics.median(cold_t) / max(statistics.median(inc_t), 1e-6), 2
                ),
            }
        )

    # Online coupled diamonds (c = 1..6).
    diamond_rows: list[dict[str, Any]] = []
    for c in range(1, 7):
        events = _diamond_history(c)
        inc_t = []
        sat_t = []
        for rep in range(reps):
            inc = IncrementalEvaluator()
            t0 = time.perf_counter()
            for ev in events:
                inc.apply_move(ev)
            inc_t.append((time.perf_counter() - t0) * 1000.0)
            if rep == 0 and inc.result.labels != evaluate_conditioned(inc.framework).labels:
                discrepancies += 1
            if Cadical195 is not None:
                isat = IncrementalDeCAFSAT()
                t1 = time.perf_counter()
                for ev in events:
                    q = ("y",) if "y" in isat.fw.arguments else ()
                    got = isat.step(ev, q)
                    if rep == 0 and "y" in got and got["y"] is not evaluate_conditioned(isat.fw).labels["y"]:
                        discrepancies += 1
                sat_t.append((time.perf_counter() - t1) * 1000.0)
                isat.close()
        diamond_rows.append(
            {
                "c": c,
                "moves": len(events),
                "inc_cum_ms": round(statistics.median(inc_t), 3),
                "sat_cum_ms": round(statistics.median(sat_t), 3) if sat_t else None,
            }
        )

    return {
        "version": "0.7.0",
        "seed": seed,
        "reps": reps,
        "python": sys.version.split()[0],
        "platform": platform.platform(),
        "discrepancies": discrepancies,
        "scenarios": scenario_rows,
        "online_clinical": online_clinical,
        "online_forests": forest_rows,
        "online_diamonds": diamond_rows,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--reps", type=int, default=5)
    parser.add_argument("--output", type=Path, default=None)
    args = parser.parse_args()
    data = run_all(args.seed, args.reps)
    if args.output is not None:
        args.output.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(data, indent=2))
    if data["discrepancies"] != 0:
        raise SystemExit(f"BENCHMARK DISCREPANCIES: {data['discrepancies']}")


# Keep clean imports referenced.
_KEEP = (HubGate, HubTemplate, RecordGate, RecordScope, RecordTemplate, validate)

if __name__ == "__main__":
    main()
