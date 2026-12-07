"""Reproducible verification-profile and performance benchmarks for DeCAF.

Measures:
  1. Hardware/software environment and repeated-timing methodology.
  2. Exact structural profile of the 5,700-framework Theorem 2 differential corpus.
  3. Head-to-head runtime comparison on 80 seeded 3-hub Boolean reconvergent
     frameworks (plus matched n=20 subset) across:
       - Per-hub (evaluate, approximate)
       - K_min conditioned (default exact)
       - K_fork conditioned
       - Exhaustive Definition 8 oracle
       - Direct DeCAF Tseitin CNF + incremental CDCL SAT (CaDiCaL195; encode & solve split)
       - Competitive SAT-based pure-Dung stable solver on Clique(F) (CaDiCaL195)
       - Exhaustive preferred-extension reference enumerator on Clique(F) (matched n=20)
  4. Adversarial & structured scaling families (serial fork-feeders, read-once K_{t,t},
     unpruned & pruned diamonds, and anytime pass-budget curve).
  5. Eight stylised multi-pathway clinical guideline scenarios.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import platform
import random
import statistics
import sys
import time
import tracemalloc
from collections import Counter, deque
from collections.abc import Callable
from dataclasses import asdict, dataclass
from itertools import combinations, permutations
from math import prod
from pathlib import Path
from typing import Literal, TypeVar

from clinical_scenarios import all_clinical_scenario_histories, all_clinical_scenarios

from decaf import (
    DeCAF,
    DependencyTemplate,
    DungAF,
    Gate,
    HubTemplate,
    IncrementalEvaluator,
    Label,
    MoveEvent,
    add_dependency,
    add_gate,
    add_option,
    add_reply,
    add_rival,
    apply_move,
    compute_fork_set,
    compute_min_conditioning_set,
    evaluate,
    evaluate_conditioned,
    evaluate_oracle,
    explain,
    is_read_once,
    sceptical_preferred,
    validate,
)

try:
    import pysat
    from pysat.solvers import Cadical195
except ImportError:  # pragma: no cover
    pysat = None  # type: ignore[assignment]
    Cadical195 = None  # type: ignore[assignment,misc]

IN, OUT, UNDEC = Label.IN, Label.OUT, Label.UNDEC
BOOLEAN_DEP = (
    DependencyTemplate.DEP_ALL,
    DependencyTemplate.DEP_ANY,
    DependencyTemplate.DEP_NONE,
)
T = TypeVar("T")


# ---------------------------------------------------------------------------
# Environment metadata & repeated timing helper
# ---------------------------------------------------------------------------


def _total_ram_gb() -> float | None:
    if sys.platform == "win32":
        class _MemStatus(ctypes.Structure):
            _fields_ = [
                ("dwLength", ctypes.c_ulong),
                ("dwMemoryLoad", ctypes.c_ulong),
                ("ullTotalPhys", ctypes.c_ulonglong),
                ("ullAvailPhys", ctypes.c_ulonglong),
                ("ullTotalPageFile", ctypes.c_ulonglong),
                ("ullAvailPageFile", ctypes.c_ulonglong),
                ("ullTotalVirtual", ctypes.c_ulonglong),
                ("ullAvailVirtual", ctypes.c_ulonglong),
                ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
            ]

        st = _MemStatus()
        st.dwLength = ctypes.sizeof(_MemStatus)
        if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st)):
            return round(st.ullTotalPhys / (1024**3), 1)
    return None


def _cpu_model() -> str:
    if sys.platform == "win32":
        try:
            import winreg

            with winreg.OpenKey(
                winreg.HKEY_LOCAL_MACHINE,
                r"HARDWARE\DESCRIPTION\System\CentralProcessor\0",
            ) as key:
                name, _ = winreg.QueryValueEx(key, "ProcessorNameString")
                return str(name).strip()
        except OSError:
            pass
    elif Path("/proc/cpuinfo").exists():
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="ignore").splitlines():
            if line.lower().startswith("model name"):
                return line.split(":", 1)[1].strip()
    return platform.processor() or platform.machine()


def environment_info(reps: int) -> dict[str, object]:
    return {
        "os": platform.platform(),
        "cpu_model": _cpu_model(),
        "processor": platform.processor() or platform.machine(),
        "cpu_count_logical": os.cpu_count(),
        "ram_gb": _total_ram_gb(),
        "python_version": sys.version.split()[0],
        "pysat_version": getattr(pysat, "__version__", None),
        "timing_repetitions": reps,
        "warmup_runs": 1,
    }


def _median_iqr_ms(
    reps: int, fn: Callable[..., T], *args: object, **kwargs: object
) -> tuple[float, float, T]:
    """Run 1 warm-up call + `reps` timed calls; return (median_ms, rep_iqr_ms, result)."""
    res = fn(*args, **kwargs)
    times: list[float] = []
    for _ in range(reps):
        t0 = time.perf_counter()
        res = fn(*args, **kwargs)
        times.append((time.perf_counter() - t0) * 1000.0)
    qs = (
        statistics.quantiles(times, n=4)
        if len(times) >= 4
        else [min(times), statistics.median(times), max(times)]
    )
    return statistics.median(times), qs[2] - qs[0], res


def _median_ms(reps: int, fn: Callable[..., T], *args: object, **kwargs: object) -> tuple[float, T]:
    """Run 1 warm-up call + `reps` timed calls; return (median_ms, result)."""
    med, _, res = _median_iqr_ms(reps, fn, *args, **kwargs)
    return med, res


def _median_split_ms(
    reps: int,
    fn: Callable[..., tuple[float, float, T]],
    *args: object,
    **kwargs: object,
) -> tuple[float, float, float, float, float, T]:
    """Warm up and repeat a (encode_ms, solve_ms, result) callable.

    Returns (med_full, med_encode, med_solve, rep_iqr_full, rep_iqr_solve, result).
    """
    _, _, res = fn(*args, **kwargs)
    encs: list[float] = []
    slvs: list[float] = []
    fulls: list[float] = []
    for _ in range(reps):
        e_ms, s_ms, res = fn(*args, **kwargs)
        encs.append(e_ms)
        slvs.append(s_ms)
        fulls.append(e_ms + s_ms)

    def _iqr(xs: list[float]) -> float:
        qs = (
            statistics.quantiles(xs, n=4)
            if len(xs) >= 4
            else [min(xs), statistics.median(xs), max(xs)]
        )
        return qs[2] - qs[0]

    return (
        statistics.median(fulls),
        statistics.median(encs),
        statistics.median(slvs),
        _iqr(fulls),
        _iqr(slvs),
        res,
    )


# ---------------------------------------------------------------------------
# Exact Tseitin CNF encoder for Definition 8 joint choice resolutions
# ---------------------------------------------------------------------------


class _CNFBuilder:
    def __init__(self) -> None:
        self._next = 1
        self.clauses: list[list[int]] = []

    def var(self) -> int:
        v = self._next
        self._next += 1
        return v

    def add_and(self, lits: list[int]) -> int:
        v = self.var()
        if not lits:
            self.clauses.append([v])
            return v
        for lit in lits:
            self.clauses.append([-v, lit])
        self.clauses.append([v, *(-lit for lit in lits)])
        return v

    def add_or(self, lits: list[int]) -> int:
        v = self.var()
        if not lits:
            self.clauses.append([-v])
            return v
        for lit in lits:
            self.clauses.append([v, -lit])
        self.clauses.append([-v, *lits])
        return v

    def bind_and(self, target: int, lits: list[int]) -> None:
        if not lits:
            self.clauses.append([target])
            return
        for lit in lits:
            self.clauses.append([-target, lit])
        self.clauses.append([target, *(-lit for lit in lits)])

    def bind_or(self, target: int, lits: list[int]) -> None:
        if not lits:
            self.clauses.append([-target])
            return
        for lit in lits:
            self.clauses.append([target, -lit])
        self.clauses.append([-target, *lits])


def encode_decaf_cnf(framework: DeCAF) -> tuple[list[list[int]], dict[str, int]]:
    """Exact CNF encoding of Definition 8 joint choice resolutions (Boolean + AT_LEAST)."""
    validate(framework)
    cnf = _CNFBuilder()
    arg_var = {a: cnf.var() for a in sorted(framework.arguments)}
    hubs = {h.id: h for h in framework.hubs}
    gates = {g.id: g for g in framework.gates}

    choose: dict[tuple[str, str | None], int] = {}
    emit_var: dict[str, int] = {}
    for hub in framework.hubs:
        c_vars: list[int] = []
        for opt in hub.options:
            cv = cnf.var()
            choose[(hub.id, opt)] = cv
            c_vars.append(cv)
            cnf.clauses.append([-cv, arg_var[opt]])
        c_none = cnf.var()
        choose[(hub.id, None)] = c_none
        c_vars.append(c_none)
        cnf.clauses.append(c_vars)
        for u, v in combinations(c_vars, 2):
            cnf.clauses.append([-u, -v])
        any_in = cnf.add_or([arg_var[opt] for opt in hub.options])
        if hub.exhaustiveness is None:
            cnf.clauses.append([-c_none, -any_in])
        else:
            cnf.clauses.append([-c_none, -arg_var[hub.exhaustiveness], -any_in])
        if hub.beta is not None:
            ev = cnf.var()
            emit_var[hub.id] = ev
            pos = [choose[(hub.id, opt)] for opt in hub.options if hub.beta[opt]]
            cnf.bind_or(ev, pos)

    orient: dict[tuple[str, str], int] = {}
    for edge in framework.attacks:
        if edge.mutual and edge.source < edge.target:
            orient[(edge.source, edge.target)] = cnf.var()

    gate_val: dict[str, int] = {}
    for gate in framework.gates:
        gv = cnf.var()
        gate_val[gate.id] = gv
        if isinstance(gate.template, DependencyTemplate):
            dep_lits = [emit_var[h] for h in gate.dependencies]
            if gate.template is DependencyTemplate.DEP_ALL:
                cnf.bind_and(gv, dep_lits)
            elif gate.template is DependencyTemplate.DEP_ANY:
                cnf.bind_or(gv, dep_lits)
            elif gate.template is DependencyTemplate.DEP_NONE:
                any_d = cnf.add_or(dep_lits)
                cnf.clauses.append([-gv, -any_d])
                cnf.clauses.append([gv, any_d])
            elif gate.template is DependencyTemplate.AT_LEAST:
                assert isinstance(gate.threshold, int)
                t = gate.threshold
                if t <= 0:
                    cnf.clauses.append([gv])
                elif t > len(dep_lits):
                    cnf.clauses.append([-gv])
                else:
                    prev: list[int | None] = [None] * (t + 1)
                    for x in dep_lits:
                        curr: list[int | None] = [None] * (t + 1)
                        for j in range(1, t + 1):
                            if j == 1:
                                curr[j] = x if prev[1] is None else cnf.add_or([prev[1], x])
                            else:
                                with_x = (
                                    None if prev[j - 1] is None else cnf.add_and([prev[j - 1], x])
                                )
                                if prev[j] is None and with_x is None:
                                    curr[j] = None
                                elif prev[j] is None:
                                    curr[j] = with_x
                                elif with_x is None:
                                    curr[j] = prev[j]
                                else:
                                    curr[j] = cnf.add_or([prev[j], with_x])
                        prev = curr
                    final_lit = prev[t]
                    assert final_lit is not None
                    cnf.clauses.append([-gv, final_lit])
                    cnf.clauses.append([gv, -final_lit])
            else:
                raise ValueError(f"SAT encoder does not support {gate.template}")
        else:
            assert gate.source_hub is not None
            h_id = gate.source_hub
            c_none = choose[(h_id, None)]
            if gate.template is HubTemplate.PRESENCE:
                cnf.clauses.append([-gv, -c_none])
                cnf.clauses.append([gv, c_none])
            elif gate.template is HubTemplate.ABSENCE:
                cnf.clauses.append([-gv, c_none])
                cnf.clauses.append([gv, -c_none])
            else:
                good: list[int] = []
                for opt in hubs[h_id].options:
                    c_opt = choose[(h_id, opt)]
                    if opt not in gate.beta:
                        uv = cnf.var()
                        good.append(cnf.add_and([c_opt, uv]))
                    else:
                        ann = gate.beta[opt]
                        if ann is True:
                            good.append(c_opt)
                        elif ann is False:
                            continue
                        else:
                            good.append(cnf.add_and([c_opt, emit_var[ann]]))
                if gate.template is HubTemplate.ALL:
                    cnf.bind_or(gv, good)
                elif gate.template is HubTemplate.ABSENCE_V:
                    any_good = cnf.add_or(good)
                    cnf.clauses.append([-gv, -any_good])
                    cnf.clauses.append([gv, any_good])
                else:
                    raise ValueError(f"SAT encoder does not support {gate.template}")

    strict_in: dict[str, list[str]] = {a: [] for a in framework.arguments}
    mutual_in: dict[str, list[str]] = {a: [] for a in framework.arguments}
    for edge in framework.attacks:
        if edge.mutual:
            mutual_in[edge.target].append(edge.source)
        else:
            strict_in[edge.target].append(edge.source)
    gate_rel: dict[str, list[str]] = {a: [] for a in framework.arguments}
    emit_rel: dict[str, list[str]] = {a: [] for a in framework.arguments}
    for link in framework.reliances:
        if link.source in gates:
            gate_rel[link.target].append(link.source)
        else:
            emit_rel[link.target].append(link.source)

    for a in sorted(framework.arguments):
        conj: list[int] = []
        for b in strict_in[a]:
            conj.append(-arg_var[b])
        for b in mutual_in[a]:
            lo, hi = (b, a) if b < a else (a, b)
            ov = orient[(lo, hi)]
            active_dir = ov if b == lo else -ov
            defeated = cnf.add_and([active_dir, arg_var[b]])
            conj.append(-defeated)
        for g in gate_rel[a]:
            conj.append(arg_var[g])
        for h in emit_rel[a]:
            conj.append(emit_var[h])
        if a in gate_val:
            conj.append(gate_val[a])
        cnf.bind_and(arg_var[a], conj)

    return cnf.clauses, arg_var


def _solve_cnf(
    clauses: list[list[int]], arg_var: dict[str, int], targets: list[str]
) -> dict[str, Label]:
    if Cadical195 is None:
        raise RuntimeError("python-sat is not installed (install with `pip install -e '.[bench]'`)")
    out: dict[str, Label] = {}
    with Cadical195(bootstrap_with=clauses) as solver:
        for a in targets:
            v = arg_var[a]
            can_in = solver.solve(assumptions=[v])
            can_out = solver.solve(assumptions=[-v])
            out[a] = IN if can_in and not can_out else OUT if can_out and not can_in else UNDEC
    return out


def evaluate_sat_split(
    framework: DeCAF, *, target: str | None = None
) -> tuple[float, float, dict[str, Label]]:
    """Return (encode_ms, solve_ms, labels) for direct DeCAF CNF + CaDiCaL195."""
    t0 = time.perf_counter()
    clauses, arg_var = encode_decaf_cnf(framework)
    t1 = time.perf_counter()
    targets = [target] if target is not None else sorted(framework.arguments)
    labels = _solve_cnf(clauses, arg_var, targets)
    t2 = time.perf_counter()
    return (t1 - t0) * 1000.0, (t2 - t1) * 1000.0, labels


def evaluate_sat(framework: DeCAF, *, target: str | None = None) -> dict[str, Label]:
    _, _, labels = evaluate_sat_split(framework, target=target)
    return labels


# ---------------------------------------------------------------------------
# Persistent activation-literal Incremental SAT baseline (CaDiCaL195)
# ---------------------------------------------------------------------------


class _TrackedHub:
    __slots__ = ("id", "options", "exhaustiveness", "beta")

    def __init__(
        self,
        hub_id: str,
        options: list[str],
        exhaustiveness: str | None,
        beta: dict[str, bool] | None,
    ) -> None:
        self.id = hub_id
        self.options = options
        self.exhaustiveness = exhaustiveness
        self.beta = beta


class IncrementalDeCAFSAT:
    """Persistent incremental CDCL SAT baseline (CaDiCaL195 + activation literals).

    Keeps one CaDiCaL195 solver alive across the entire append-only move stream.
    Each argument, hub, and gate owns an activation literal guarding its defining
    Tseitin clauses. When a move modifies an entity, its old activation literal is
    permanently falsified (allowing CaDiCaL to garbage-collect stale clauses), a
    fresh activation literal is allocated, and only the modified entity's clauses
    are emitted — preserving all untouched clauses and learned conflict clauses.
    Supports both affected-cone all-argument queries and single-target queries.
    """

    def __init__(self) -> None:
        if Cadical195 is None:
            raise RuntimeError(
                "python-sat is not installed (install with `pip install -e '.[bench]'`)"
            )
        self._solver = Cadical195()
        self._next_var = 1
        # Active activation literals stored in a flat buffer whose last slot is
        # reserved for the query assumption literal (+v or -v).
        self._assump_buf: list[int] = [0]
        self._active_pos: dict[int, int] = {}

        self.arg_var: dict[str, int] = {}
        self._arg_act: dict[str, int] = {}
        self._strict_in: dict[str, list[str]] = {}
        self._mutual_in: dict[str, list[str]] = {}
        self._gate_rel: dict[str, list[str]] = {}
        self._emit_rel: dict[str, list[str]] = {}
        self._orient: dict[tuple[str, str], int] = {}

        self._hubs: dict[str, _TrackedHub] = {}
        self._choose: dict[tuple[str, str | None], int] = {}
        self._emit_var: dict[str, int] = {}
        self._hub_act: dict[str, int] = {}

        self._gates: dict[str, Gate] = {}
        self._gate_val: dict[str, int] = {}
        self._gate_act: dict[str, int] = {}

        # Forward reachability indices for exact affected-cone query pruning.
        self._arg_out: dict[str, list[str]] = {}
        self._arg_to_hub: dict[str, str] = {}
        self._hub_emit_targets: dict[str, list[str]] = {}
        self._hub_gates: dict[str, set[str]] = {}

        self.labels: dict[str, Label] = {}

    def close(self) -> None:
        self._solver.delete()

    def __enter__(self) -> IncrementalDeCAFSAT:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    def _var(self) -> int:
        v = self._next_var
        self._next_var += 1
        return v

    def _alloc_act(self) -> int:
        act = self._var()
        pos = len(self._assump_buf) - 1
        self._assump_buf[pos] = act
        self._assump_buf.append(0)
        self._active_pos[act] = pos
        return act

    def _deactivate(self, old_act: int) -> None:
        self._solver.add_clause([-old_act])
        pos = self._active_pos.pop(old_act)
        last_act_pos = len(self._assump_buf) - 2
        if pos != last_act_pos:
            moved = self._assump_buf[last_act_pos]
            self._assump_buf[pos] = moved
            self._active_pos[moved] = pos
        self._assump_buf.pop(last_act_pos)

    def _add_clause(self, act: int, lits: list[int]) -> None:
        self._solver.add_clause([-act, *lits])

    def _add_and(self, act: int, lits: list[int]) -> int:
        v = self._var()
        if not lits:
            self._add_clause(act, [v])
            return v
        for lit in lits:
            self._add_clause(act, [-v, lit])
        self._add_clause(act, [v, *(-lit for lit in lits)])
        return v

    def _add_or(self, act: int, lits: list[int]) -> int:
        v = self._var()
        if not lits:
            self._add_clause(act, [-v])
            return v
        for lit in lits:
            self._add_clause(act, [v, -lit])
        self._add_clause(act, [-v, *lits])
        return v

    def _bind_and(self, act: int, target: int, lits: list[int]) -> None:
        if not lits:
            self._add_clause(act, [target])
            return
        for lit in lits:
            self._add_clause(act, [-target, lit])
        self._add_clause(act, [target, *(-lit for lit in lits)])

    def _bind_or(self, act: int, target: int, lits: list[int]) -> None:
        if not lits:
            self._add_clause(act, [-target])
            return
        for lit in lits:
            self._add_clause(act, [target, -lit])
        self._add_clause(act, [-target, *lits])

    def _ensure_arg(self, arg_id: str) -> None:
        if arg_id in self.arg_var:
            return
        self.arg_var[arg_id] = self._var()
        self._strict_in[arg_id] = []
        self._mutual_in[arg_id] = []
        self._gate_rel[arg_id] = []
        self._emit_rel[arg_id] = []
        self._arg_out[arg_id] = []

    def _rebind_arg(self, arg_id: str) -> None:
        old = self._arg_act.get(arg_id)
        if old is not None:
            self._deactivate(old)
        act = self._alloc_act()
        self._arg_act[arg_id] = act

        conj: list[int] = []
        for b in self._strict_in[arg_id]:
            conj.append(-self.arg_var[b])
        for b in self._mutual_in[arg_id]:
            lo, hi = (b, arg_id) if b < arg_id else (arg_id, b)
            ov = self._orient[(lo, hi)]
            active_dir = ov if b == lo else -ov
            defeated = self._add_and(act, [active_dir, self.arg_var[b]])
            conj.append(-defeated)
        for g in self._gate_rel[arg_id]:
            conj.append(self.arg_var[g])
        for h in self._emit_rel[arg_id]:
            conj.append(self._emit_var[h])
        if arg_id in self._gate_val:
            conj.append(self._gate_val[arg_id])
        self._bind_and(act, self.arg_var[arg_id], conj)

    def _rebind_hub(self, hub_id: str) -> None:
        old = self._hub_act.get(hub_id)
        if old is not None:
            self._deactivate(old)
        act = self._alloc_act()
        self._hub_act[hub_id] = act
        hub = self._hubs[hub_id]

        c_vars: list[int] = []
        for opt in hub.options:
            cv = self._choose[(hub_id, opt)]
            c_vars.append(cv)
            self._add_clause(act, [-cv, self.arg_var[opt]])
        c_none = self._choose[(hub_id, None)]
        c_vars.append(c_none)
        self._add_clause(act, c_vars)
        for u, v in combinations(c_vars, 2):
            self._add_clause(act, [-u, -v])
        any_in = self._add_or(act, [self.arg_var[opt] for opt in hub.options])
        if hub.exhaustiveness is None:
            self._add_clause(act, [-c_none, -any_in])
        else:
            self._add_clause(act, [-c_none, -self.arg_var[hub.exhaustiveness], -any_in])
        if hub.beta is not None:
            ev = self._emit_var[hub_id]
            pos = [self._choose[(hub_id, opt)] for opt in hub.options if hub.beta[opt]]
            self._bind_or(act, ev, pos)

    def _rebind_gate(self, gate_id: str) -> None:
        old = self._gate_act.get(gate_id)
        if old is not None:
            self._deactivate(old)
        act = self._alloc_act()
        self._gate_act[gate_id] = act
        gate = self._gates[gate_id]
        gv = self._gate_val[gate_id]

        if isinstance(gate.template, DependencyTemplate):
            dep_lits = [self._emit_var[h] for h in gate.dependencies]
            if gate.template is DependencyTemplate.DEP_ALL:
                self._bind_and(act, gv, dep_lits)
            elif gate.template is DependencyTemplate.DEP_ANY:
                self._bind_or(act, gv, dep_lits)
            elif gate.template is DependencyTemplate.DEP_NONE:
                any_d = self._add_or(act, dep_lits)
                self._add_clause(act, [-gv, -any_d])
                self._add_clause(act, [gv, any_d])
            elif gate.template is DependencyTemplate.AT_LEAST:
                assert isinstance(gate.threshold, int)
                t = gate.threshold
                if t <= 0:
                    self._add_clause(act, [gv])
                elif t > len(dep_lits):
                    self._add_clause(act, [-gv])
                else:
                    prev: list[int | None] = [None] * (t + 1)
                    for x in dep_lits:
                        curr: list[int | None] = [None] * (t + 1)
                        for j in range(1, t + 1):
                            if j == 1:
                                curr[j] = (
                                    x if prev[1] is None else self._add_or(act, [prev[1], x])
                                )
                            else:
                                with_x = (
                                    None
                                    if prev[j - 1] is None
                                    else self._add_and(act, [prev[j - 1], x])
                                )
                                if prev[j] is None and with_x is None:
                                    curr[j] = None
                                elif prev[j] is None:
                                    curr[j] = with_x
                                elif with_x is None:
                                    curr[j] = prev[j]
                                else:
                                    curr[j] = self._add_or(act, [prev[j], with_x])
                        prev = curr
                    final_lit = prev[t]
                    assert final_lit is not None
                    self._add_clause(act, [-gv, final_lit])
                    self._add_clause(act, [gv, -final_lit])
            else:
                raise ValueError(f"Incremental SAT does not support {gate.template}")
        else:
            assert gate.source_hub is not None
            h_id = gate.source_hub
            c_none = self._choose[(h_id, None)]
            if gate.template is HubTemplate.PRESENCE:
                self._add_clause(act, [-gv, -c_none])
                self._add_clause(act, [gv, c_none])
            elif gate.template is HubTemplate.ABSENCE:
                self._add_clause(act, [-gv, c_none])
                self._add_clause(act, [gv, -c_none])
            else:
                good: list[int] = []
                for opt in self._hubs[h_id].options:
                    c_opt = self._choose[(h_id, opt)]
                    if opt not in gate.beta:
                        uv = self._var()
                        good.append(self._add_and(act, [c_opt, uv]))
                    else:
                        ann = gate.beta[opt]
                        if ann is True:
                            good.append(c_opt)
                        elif ann is False:
                            continue
                        else:
                            good.append(self._add_and(act, [c_opt, self._emit_var[ann]]))
                if gate.template is HubTemplate.ALL:
                    self._bind_or(act, gv, good)
                elif gate.template is HubTemplate.ABSENCE_V:
                    any_good = self._add_or(act, good)
                    self._add_clause(act, [-gv, -any_good])
                    self._add_clause(act, [gv, any_good])
                else:
                    raise ValueError(f"Incremental SAT does not support {gate.template}")

    def _affected_args(self, seed_args: list[str], seed_hubs: list[str]) -> set[str]:
        seen_args: set[str] = set(seed_args)
        seen_hubs: set[str] = set(seed_hubs)
        aq: deque[str] = deque(seed_args)
        hq: deque[str] = deque(seed_hubs)
        while aq or hq:
            while aq:
                a = aq.popleft()
                for nxt in self._arg_out[a]:
                    if nxt not in seen_args:
                        seen_args.add(nxt)
                        aq.append(nxt)
                h = self._arg_to_hub.get(a)
                if h is not None and h not in seen_hubs:
                    seen_hubs.add(h)
                    hq.append(h)
            while hq:
                h = hq.popleft()
                for t in self._hub_emit_targets.get(h, ()):
                    if t not in seen_args:
                        seen_args.add(t)
                        aq.append(t)
                for g in self._hub_gates.get(h, ()):
                    if g not in seen_args:
                        seen_args.add(g)
                        aq.append(g)
        return seen_args

    def _query_arg(self, arg_id: str) -> Label:
        v = self.arg_var[arg_id]
        self._assump_buf[-1] = v
        can_in = self._solver.solve(assumptions=self._assump_buf)
        self._assump_buf[-1] = -v
        can_out = self._solver.solve(assumptions=self._assump_buf)
        lbl = IN if can_in and not can_out else OUT if can_out and not can_in else UNDEC
        self.labels[arg_id] = lbl
        return lbl

    def apply_move(
        self,
        event: MoveEvent,
        *,
        query_mode: Literal["affected", "target", "none"] = "affected",
        target: str | None = None,
    ) -> int:
        """Apply one append-only move incrementally and return number of queried args."""
        seed_args: list[str] = []
        seed_hubs: list[str] = []
        kind = event.kind

        if kind == "reply":
            arg_id = event.arg_id
            self._ensure_arg(arg_id)
            for src in event.reliances:
                self._emit_rel[arg_id].append(src)
                self._hub_emit_targets.setdefault(src, []).append(arg_id)
            if event.target_id is not None:
                tgt = event.target_id
                if event.mutual:
                    lo, hi = (arg_id, tgt) if arg_id < tgt else (tgt, arg_id)
                    self._orient[(lo, hi)] = self._var()
                    self._mutual_in[tgt].append(arg_id)
                    self._mutual_in[arg_id].append(tgt)
                    self._arg_out[arg_id].append(tgt)
                    self._arg_out[tgt].append(arg_id)
                else:
                    self._strict_in[tgt].append(arg_id)
                    self._arg_out[arg_id].append(tgt)
                self._rebind_arg(arg_id)
                self._rebind_arg(tgt)
                seed_args.extend((arg_id, tgt))
            else:
                self._rebind_arg(arg_id)
                seed_args.append(arg_id)

        elif kind == "dependency":
            assert event.hub_id is not None
            h_id = event.hub_id
            arg_id = event.arg_id
            self._ensure_arg(arg_id)
            self._rebind_arg(arg_id)
            self._hubs[h_id] = _TrackedHub(h_id, [arg_id], None, {arg_id: True})
            self._choose[(h_id, arg_id)] = self._var()
            self._choose[(h_id, None)] = self._var()
            self._emit_var[h_id] = self._var()
            self._hub_emit_targets.setdefault(h_id, [])
            self._hub_gates.setdefault(h_id, set())
            self._arg_to_hub[arg_id] = h_id
            self._rebind_hub(h_id)
            seed_args.append(arg_id)
            seed_hubs.append(h_id)

        elif kind in ("rival", "option"):
            assert event.hub_id is not None
            h_id = event.hub_id
            arg_id = event.arg_id
            self._ensure_arg(arg_id)
            self._rebind_arg(arg_id)
            seed_args.append(arg_id)
            exh = event.exhaustiveness_id
            if exh is not None:
                self._ensure_arg(exh)
                self._rebind_arg(exh)
                seed_args.append(exh)
                self._arg_to_hub[exh] = h_id
            if h_id not in self._hubs:
                self._hubs[h_id] = _TrackedHub(h_id, [arg_id], exh, None)
                self._choose[(h_id, None)] = self._var()
                self._hub_emit_targets.setdefault(h_id, [])
                self._hub_gates.setdefault(h_id, set())
            else:
                hub = self._hubs[h_id]
                hub.options.append(arg_id)
                if exh is not None:
                    hub.exhaustiveness = exh
                if kind == "rival":
                    assert hub.beta is not None and event.beta_value is not None
                    hub.beta[arg_id] = event.beta_value
            self._choose[(h_id, arg_id)] = self._var()
            self._arg_to_hub[arg_id] = h_id
            self._rebind_hub(h_id)
            for g_id in self._hub_gates.get(h_id, ()):
                if self._gates[g_id].source_hub == h_id:
                    self._rebind_gate(g_id)
            seed_hubs.append(h_id)

        elif kind == "gate":
            assert event.spec is not None and event.target_id is not None
            gate = event.spec
            g_id = gate.id
            tgt = event.target_id
            self._ensure_arg(g_id)
            self._gates[g_id] = gate
            self._gate_val[g_id] = self._var()
            self._rebind_gate(g_id)
            if event.edge_kind == "attack":
                self._strict_in[tgt].append(g_id)
            else:
                self._gate_rel[tgt].append(g_id)
            self._arg_out[g_id].append(tgt)
            if gate.source_hub is not None:
                self._hub_gates.setdefault(gate.source_hub, set()).add(g_id)
                for v in gate.beta.values():
                    if isinstance(v, str):
                        self._hub_gates.setdefault(v, set()).add(g_id)
            else:
                for h_id in gate.dependencies:
                    self._hub_gates.setdefault(h_id, set()).add(g_id)
            self._rebind_arg(g_id)
            self._rebind_arg(tgt)
            seed_args.extend((g_id, tgt))

        elif kind == "annotate":
            assert event.option_id is not None and event.annotation_value is not None
            g_id = event.arg_id
            old_g = self._gates[g_id]
            new_beta = dict(old_g.beta)
            new_beta[event.option_id] = event.annotation_value
            self._gates[g_id] = Gate(
                old_g.id, old_g.template, old_g.source_hub, new_beta, old_g.dependencies
            )
            if isinstance(event.annotation_value, str):
                self._hub_gates.setdefault(event.annotation_value, set()).add(g_id)
            self._rebind_gate(g_id)
            seed_args.append(g_id)

        else:
            raise ValueError(f"unknown move kind: {kind!r}")

        if query_mode == "none":
            return 0
        if query_mode == "target":
            if target is not None and target in self.arg_var:
                self._query_arg(target)
                return 1
            return 0
        affected = self._affected_args(seed_args, seed_hubs)
        for a in affected:
            self._query_arg(a)
        return len(affected)


def clique_encode_boolean(framework: DeCAF) -> DungAF:
    """Definition 12 clique encoding for Boolean unattacked-exhaustiveness benchmarks."""
    arguments = set(framework.arguments)
    attacks = {(e.source, e.target) for e in framework.attacks}
    hubs = {h.id: h for h in framework.hubs}

    def node(name: str) -> str:
        while name in arguments:
            name += "#"
        arguments.add(name)
        return name

    def nor(inputs: list[str], output: str) -> None:
        attacks.update((a, output) for a in inputs)

    def negate(source: str, name: str) -> str:
        n = node(name)
        nor([source], n)
        return n

    def or_into(inputs: list[str], output: str, name: str) -> None:
        nb = node(name)
        nor(inputs, nb)
        nor([nb], output)

    def and_into(inputs: list[str], output: str, name: str) -> None:
        nor([negate(a, f"not({name},{i})") for i, a in enumerate(inputs)], output)

    emitters: dict[str, str] = {}
    for hub in framework.hubs:
        if len(hub.options) >= 2:
            attacks.update(permutations(hub.options, 2))
        if hub.beta is not None:
            em = emitters[hub.id] = node(f"emit({hub.id})")
            or_into([o for o in hub.options if hub.beta[o]], em, f"np({hub.id})")

    for gate in framework.gates:
        if gate.source_hub is None:
            deps = [emitters[h] for h in gate.dependencies]
            if gate.template is DependencyTemplate.DEP_ALL:
                and_into(deps, gate.id, gate.id)
            elif gate.template is DependencyTemplate.DEP_ANY:
                or_into(deps, gate.id, f"nd({gate.id})")
            else:
                nor(deps, gate.id)
            continue
        good: list[str] = []
        for opt in hubs[gate.source_hub].options:
            ann = gate.beta.get(opt)
            if gate.template in (HubTemplate.PRESENCE, HubTemplate.ABSENCE) or ann is True:
                good.append(opt)
            elif ann is not False:
                key = f"{gate.id},{opt}"
                if ann is None:
                    u = node(f"u({key})")
                    ub = node(f"ub({key})")
                    attacks.update(((u, ub), (ub, u)))
                    val = u
                else:
                    val = emitters[ann]
                pos = node(f"g({key})")
                and_into([opt, val], pos, key)
                good.append(pos)
        if gate.template in (HubTemplate.ALL, HubTemplate.PRESENCE):
            or_into(good, gate.id, f"ng({gate.id})")
        else:
            sg = node(f"sg({gate.id})")
            or_into(good, sg, f"ng({gate.id})")
            nor([sg], gate.id)

    for link in framework.reliances:
        src = emitters.get(link.source, link.source)
        h = negate(src, f"rel({link.source},{link.target})")
        nor([h], link.target)
    return DungAF(frozenset(arguments), frozenset(attacks))


def evaluate_clique_sat_split(
    framework: DeCAF, *, target: str | None = None
) -> tuple[float, float, dict[str, Label]]:
    """Competitive SAT-based pure-Dung stable/preferred solver on Clique(F) (ICCMA style).

    Encodes Clarke's completion `a <-> AND_{(b,a) in R} not b` directly on Clique(F)
    (valid because every preferred extension of Clique(F) is stable by Appendix B Step 1).
    Returns (encode_ms, solve_ms, original_argument_labels).
    """
    t0 = time.perf_counter()
    af = clique_encode_boolean(framework)
    cnf = _CNFBuilder()
    var = {a: cnf.var() for a in sorted(af.arguments)}
    attackers: dict[str, list[str]] = {a: [] for a in af.arguments}
    for src, dst in af.attacks:
        attackers[dst].append(src)
    for a in sorted(af.arguments):
        cnf.bind_and(var[a], [-var[b] for b in attackers[a]])
    t1 = time.perf_counter()
    targets = [target] if target is not None else sorted(framework.arguments)
    labels = _solve_cnf(cnf.clauses, var, targets)
    t2 = time.perf_counter()
    return (t1 - t0) * 1000.0, (t2 - t1) * 1000.0, labels


# ---------------------------------------------------------------------------
# Structured / adversarial graph family generators
# ---------------------------------------------------------------------------


def make_serial_fork_feeder(chain_len: int, arity: int = 2) -> DeCAF:
    fw = add_reply(DeCAF(), "y")
    for i in range(chain_len):
        h = f"C{i}"
        for j in range(arity):
            fw = add_option(
                fw,
                h,
                f"c{i}_{j}",
                hub_type="choice",
                exhaustiveness_id=f"ec{i}" if j == 1 else None,
            )
    for j in range(arity):
        fw = add_option(
            fw, "Hf", f"f_{j}", hub_type="choice", exhaustiveness_id="ef" if j == 1 else None
        )
    for i in range(chain_len):
        src = f"C{i}"
        target = f"c{i + 1}_0" if i + 1 < chain_len else "f_0"
        beta = {f"c{i}_{j}": (j == 0) for j in range(arity)}
        fw = add_gate(
            fw, f"link{i}", target, "attack", Gate(f"link{i}", HubTemplate.ALL, src, beta)
        )
    for j in range(arity):
        beta = {f"f_{r}": (r == j) for r in range(arity)}
        fw = add_gate(
            fw, f"fork{j}", "y", "attack", Gate(f"fork{j}", HubTemplate.ALL, "Hf", beta)
        )
    return fw


def make_read_once_ktt(t: int) -> DeCAF:
    fw = DeCAF()
    for i in range(t):
        fw = add_dependency(fw, f"D{i}", f"d{i}", "fact")
        fw = add_rival(fw, f"D{i}", f"r{i}", False, exhaustiveness_id=f"e{i}")
    hub_ids = tuple(f"D{i}" for i in range(t))
    for j in range(t):
        fw = add_reply(fw, f"tree{j}", reliances=hub_ids)
        fw = add_reply(fw, f"obj{j}", f"tree{j}")
    return fw


def make_reconvergent_diamonds(
    c: int, k: int = 2, *, upstream_pruning: bool = False
) -> DeCAF:
    fw = DeCAF()
    for i in range(c):
        h = f"H{i}"
        for j in range(k):
            fw = add_option(
                fw,
                h,
                f"x{i}_{j}",
                hub_type="choice",
                exhaustiveness_id=f"e{i}" if j == 1 else None,
            )
        fw = add_reply(fw, f"y{i}")
        for j in range(k):
            beta = {f"x{i}_{r}": (r == j) for r in range(k)}
            fw = add_gate(
                fw, f"g{i}_{j}", f"y{i}", "attack", Gate(f"g{i}_{j}", HubTemplate.ALL, h, beta)
            )
    for i in range(c - 1):
        beta = {f"x{i}_{r}": (r == 0) for r in range(k)}
        if upstream_pruning:
            for j in range(1, k):
                fw = add_gate(
                    fw,
                    f"prune{i}_{j}",
                    f"x{i + 1}_{j}",
                    "attack",
                    Gate(f"prune{i}_{j}", HubTemplate.ALL, f"H{i}", beta),
                )
        else:
            fw = add_gate(
                fw,
                f"couple{i}",
                f"y{i + 1}",
                "attack",
                Gate(f"couple{i}", HubTemplate.ALL, f"H{i}", beta),
            )
    return fw


def make_mixed_reconvergent_sample(rng: random.Random, n_hubs: int = 3) -> DeCAF:
    fw = DeCAF()
    for i in range(2):
        fw = add_dependency(fw, f"D{i}", f"d{i}", "fact")
        if rng.random() < 0.4:
            fw = add_reply(fw, f"atk_d{i}", f"d{i}", mutual=rng.random() < 0.5)
    fw = add_dependency(fw, "R", "r0", "fact")
    fw = add_rival(fw, "R", "r1", rng.random() < 0.35, exhaustiveness_id="er")

    fw = add_reply(add_reply(add_reply(fw, "y"), "o", "y"), "u", "o")
    hubs = [f"H{i}" for i in range(n_hubs)]
    opts: dict[str, list[str]] = {}
    for h in hubs:
        k = rng.choice((2, 2, 3))
        opts[h] = [f"{h}_{j}" for j in range(k)]
        for j, opt in enumerate(opts[h]):
            fw = add_option(
                fw, h, opt, hub_type="choice", exhaustiveness_id=f"e_{h}" if j == 1 else None
            )
        if rng.random() < 0.25:
            fw = add_reply(fw, f"m_{h}", opts[h][0], mutual=True)

    dep_inputs = rng.choice((("D0", "D1"), ("D0", "R"), ("D0", "D1", "R")))
    fw = add_gate(
        fw,
        "dep_g",
        rng.choice(("y", "o", "u")),
        rng.choice(("attack", "reliance")),
        Gate("dep_g", rng.choice(BOOLEAN_DEP), dependencies=dep_inputs),
    )

    for i, h in enumerate(hubs):
        vals = [True, False, *rng.choices((True, False, "D0", "R"), k=len(opts[h]) - 2)]
        rng.shuffle(vals)
        beta1 = dict(zip(opts[h], vals, strict=True))
        fw = add_gate(
            fw,
            f"ga_{h}",
            rng.choice(("y", "o", "u")),
            rng.choice(("attack", "reliance")),
            Gate(f"ga_{h}", rng.choice((HubTemplate.ALL, HubTemplate.ABSENCE_V)), h, beta1),
        )
        target2 = opts[hubs[i + 1]][0] if i + 1 < len(hubs) else rng.choice(("y", "u"))
        beta2 = {
            opt: (not v if isinstance(v, bool) else rng.choice((True, False)))
            for opt, v in beta1.items()
        }
        fw = add_gate(
            fw,
            f"gb_{h}",
            target2,
            rng.choice(("attack", "reliance")),
            Gate(f"gb_{h}", rng.choice((HubTemplate.ALL, HubTemplate.ABSENCE_V)), h, beta2),
        )
    return fw


# ---------------------------------------------------------------------------
# Benchmark runners
# ---------------------------------------------------------------------------


def profile_theorem2_corpus() -> dict[str, object]:
    """Profile the exact 5,700-framework corpus from tests/test_theorem2.py (matched RNG)."""
    tests_dir = Path(__file__).resolve().parent.parent / "tests"
    sys.path.insert(0, str(tests_dir))
    import test_theorem2 as t2  # type: ignore[import-not-found]

    samples: list[DeCAF] = []
    for seed, count in ((2001, 480), (2002, 5100)):
        rng = random.Random(seed)
        for i in range(count):
            fw = t2._sample(rng, i)
            samples.append(fw)
            # Consume identical trailing RNG draws as test_theorem2 so every
            # drawn framework matches the differential test suite verbatim.
            hubs = tuple(hub.id for hub in fw.hubs)
            for _ in hubs:
                rng.random()
                rng.choice((0.25, 0.6, 0.8))
            rng.randint(0, 7)
            for _ in range(2):
                for _ in hubs:
                    rng.random()

    rng_chain = random.Random(2003)
    for _ in range(120):
        fw = t2._chained_sample(rng_chain)
        samples.append(fw)
        for _ in range(8):
            rng_chain.randint(0, 7)

    arg_counts: list[int] = []
    hub_counts: list[int] = []
    edge_counts: list[int] = []
    gate_counts: list[int] = []
    mutual_counts: list[int] = []
    rival_hub_counts: list[int] = []
    challenged_eps = 0
    undef_links = 0
    k_fork_sizes: Counter[int] = Counter()
    k_min_sizes: Counter[int] = Counter()
    nonempty_fork = 0
    strict_savings = 0
    imprecise_baseline = 0
    total_decidable = 0
    total_lost_undec = 0
    role_decidable: Counter[str] = Counter()
    role_lost: Counter[str] = Counter()
    gate_template_counts: Counter[str] = Counter()

    for fw in samples:
        arg_counts.append(len(fw.arguments))
        hub_counts.append(len(fw.hubs))
        edge_counts.append(len(fw.attacks) + len(fw.reliances))
        gate_counts.append(len(fw.gates))
        mutual_counts.append(sum(e.mutual for e in fw.attacks) // 2)
        rival_hub_counts.append(sum(h.is_dependency and len(h.options) >= 2 for h in fw.hubs))
        for g in fw.gates:
            gate_template_counts[g.template.value] += 1
            if g.source_hub is not None:
                h = next(hub for hub in fw.hubs if hub.id == g.source_hub)
                undef_links += sum(opt not in g.beta for opt in h.options)

        graph = validate(fw)
        choice_opts = {o for h in fw.hubs if not h.is_dependency for o in h.options}
        gate_ids = {g.id for g in fw.gates}
        eps_ids = {h.exhaustiveness for h in fw.hubs if h.exhaustiveness is not None}
        dep_side_args = {
            a
            for root, args in graph.trees.items()
            if ("tree", root) in graph.dependency_side
            for a in args
        }
        non_mutual_out = {e.source for e in fw.attacks if not e.mutual} | {
            r.source for r in fw.reliances if r.source in gate_ids
        }

        base = evaluate(fw)
        for h in fw.hubs:
            if h.exhaustiveness is not None and base.labels[h.exhaustiveness] is not IN:
                challenged_eps += 1
        kf = compute_fork_set(fw, base)
        km = compute_min_conditioning_set(fw, base)
        k_fork_sizes[len(kf)] += 1
        k_min_sizes[len(km)] += 1
        if kf:
            nonempty_fork += 1
            if km < kf:
                strict_savings += 1
        exact = evaluate_conditioned(fw, km)
        if base.labels != exact.labels:
            imprecise_baseline += 1
        for a, lbl in exact.labels.items():
            if lbl is not UNDEC:
                total_decidable += 1
                if a in dep_side_args or a in eps_ids:
                    role = "dependency_or_eps"
                elif a in choice_opts:
                    role = "hub_option"
                elif a in gate_ids:
                    role = "criterion_gate"
                elif a not in non_mutual_out:
                    role = "root_decision"
                else:
                    role = "intermediate_reply"
                role_decidable[role] += 1
                if base.labels[a] is UNDEC:
                    total_lost_undec += 1
                    role_lost[role] += 1

    role_breakdown = {
        role: {
            "decidable": role_decidable[role],
            "lost": role_lost[role],
            "lost_pct": round(100.0 * role_lost[role] / max(1, role_decidable[role]), 2),
        }
        for role in (
            "root_decision",
            "hub_option",
            "criterion_gate",
            "intermediate_reply",
            "dependency_or_eps",
        )
    }

    return {
        "total_frameworks": len(samples),
        "arguments": {
            "min": min(arg_counts),
            "mean": round(statistics.mean(arg_counts), 2),
            "max": max(arg_counts),
        },
        "hubs": {
            "min": min(hub_counts),
            "mean": round(statistics.mean(hub_counts), 2),
            "max": max(hub_counts),
        },
        "edges": {
            "min": min(edge_counts),
            "mean": round(statistics.mean(edge_counts), 2),
            "max": max(edge_counts),
        },
        "gates": {
            "min": min(gate_counts),
            "mean": round(statistics.mean(gate_counts), 2),
            "max": max(gate_counts),
        },
        "mutual_pairs_mean": round(statistics.mean(mutual_counts), 2),
        "rival_hubs_mean": round(statistics.mean(rival_hub_counts), 2),
        "challenged_exhaustiveness_hubs": challenged_eps,
        "undefined_value_links_total": undef_links,
        "gate_templates": dict(sorted(gate_template_counts.items())),
        "k_fork_size_distribution": dict(sorted(k_fork_sizes.items())),
        "k_min_size_distribution": dict(sorted(k_min_sizes.items())),
        "nonempty_k_fork_count": nonempty_fork,
        "strict_savings_count": strict_savings,
        "strict_savings_overall_pct": round(100.0 * strict_savings / len(samples), 2),
        "strict_savings_among_nonempty_fork_pct": round(
            100.0 * strict_savings / max(1, nonempty_fork), 2
        ),
        "baseline_imprecise_frameworks": imprecise_baseline,
        "baseline_imprecise_frameworks_pct": round(100.0 * imprecise_baseline / len(samples), 2),
        "baseline_lost_decidable_labels_pct": round(
            100.0 * total_lost_undec / max(1, total_decidable), 2
        ),
        "baseline_lost_by_role": role_breakdown,
    }


def _stats(xs: list[float], rep_iqrs: list[float] | None = None) -> dict[str, float]:
    qs = statistics.quantiles(xs, n=4) if len(xs) >= 4 else [min(xs), statistics.median(xs), max(xs)]
    out = {
        "median_ms": round(statistics.median(xs), 3),
        "iqr_ms": round(qs[2] - qs[0], 3),
        "mean_ms": round(statistics.mean(xs), 3),
        "max_ms": round(max(xs), 3),
    }
    if rep_iqrs is not None:
        out["median_rep_iqr_ms"] = round(statistics.median(rep_iqrs), 3)
    return out


def _paired_speedup(other: list[float], base: list[float]) -> dict[str, float]:
    ratios = [o / max(b, 1e-6) for o, b in zip(other, base, strict=True)]
    qs = (
        statistics.quantiles(ratios, n=4)
        if len(ratios) >= 4
        else [min(ratios), statistics.median(ratios), max(ratios)]
    )
    return {
        "median_x": round(statistics.median(ratios), 2),
        "iqr_x": round(qs[2] - qs[0], 2),
        "min_x": round(min(ratios), 2),
        "max_x": round(max(ratios), 2),
        "win_rate_pct": round(100.0 * sum(r > 1.0 for r in ratios) / max(1, len(ratios)), 1),
    }


def bench_head_to_head(seed: int, count: int, reps: int) -> dict[str, object]:
    """Compare all baselines on 80 seeded 3-hub Boolean reconvergent frameworks.

    Reports both symmetric end-to-end regimes (automatic K_min discovery + conditioning
    vs. encode+solve SAT) and prepared regimes (given K_min vs. solve-only SAT), plus
    within-instance repetition IQRs.
    """
    rng = random.Random(seed)
    metrics: dict[str, list[float]] = {
        k: []
        for k in (
            "per_hub",
            "k_min_e2e",
            "k_min",
            "k_fork",
            "oracle",
            "sat_full",
            "sat_full_encode",
            "sat_full_solve",
            "sat_target",
            "clique_sat_full",
            "clique_sat_encode",
            "clique_sat_solve",
            "clique_sat_target",
            "clique_enum",
        )
    }
    rep_iqrs: dict[str, list[float]] = {
        k: []
        for k in (
            "per_hub",
            "k_min_e2e",
            "k_min",
            "k_fork",
            "oracle",
            "sat_full",
            "sat_full_solve",
            "sat_target",
            "clique_sat_full",
            "clique_sat_solve",
            "clique_sat_target",
        )
    }
    lost_labels = 0
    decidable_labels = 0
    kmin_worlds: list[int] = []
    kfork_worlds: list[int] = []
    oracle_resolutions: list[int] = []

    for idx in range(count):
        fw = make_mixed_reconvergent_sample(rng, n_hubs=3)
        ms_base, iq_base, base = _median_iqr_ms(reps, evaluate, fw)
        ms_e2e, iq_e2e, r_e2e = _median_iqr_ms(reps, evaluate_conditioned, fw)
        kf = compute_fork_set(fw, base)
        km = compute_min_conditioning_set(fw, base)
        ms_km, iq_km, r_km = _median_iqr_ms(reps, evaluate_conditioned, fw, km)
        ms_kf, iq_kf, r_kf = _median_iqr_ms(reps, evaluate_conditioned, fw, kf)
        ms_or, iq_or, r_or = _median_iqr_ms(reps, evaluate_oracle, fw)

        # Direct DeCAF SAT (encode + solve split)
        ms_sf, ms_se, ms_ss, iq_sf, iq_ss, r_sf = _median_split_ms(reps, evaluate_sat_split, fw)
        ms_so, iq_so, _ = _median_iqr_ms(reps, evaluate_sat, fw, target="y")

        # Competitive SAT-based pure-Dung clique solver (encode + solve split)
        ms_cf, ms_ce, ms_cs, iq_cf, iq_cs, r_cs = _median_split_ms(
            reps, evaluate_clique_sat_split, fw
        )
        ms_cst, iq_cst, _ = _median_iqr_ms(
            reps, lambda f=fw: evaluate_clique_sat_split(f, target="y")[2]
        )

        # Verify 100% agreement across ALL exact solvers (including display_labels == Clique-SAT!)
        assert r_e2e.labels == r_km.labels == r_kf.labels == r_or.labels == r_sf
        assert r_e2e.display_labels == r_km.display_labels == r_cs

        metrics["per_hub"].append(ms_base)
        rep_iqrs["per_hub"].append(iq_base)
        metrics["k_min_e2e"].append(ms_e2e)
        rep_iqrs["k_min_e2e"].append(iq_e2e)
        metrics["k_min"].append(ms_km)
        rep_iqrs["k_min"].append(iq_km)
        metrics["k_fork"].append(ms_kf)
        rep_iqrs["k_fork"].append(iq_kf)
        metrics["oracle"].append(ms_or)
        rep_iqrs["oracle"].append(iq_or)
        metrics["sat_full_encode"].append(ms_se)
        metrics["sat_full_solve"].append(ms_ss)
        rep_iqrs["sat_full_solve"].append(iq_ss)
        metrics["sat_full"].append(ms_sf)
        rep_iqrs["sat_full"].append(iq_sf)
        metrics["sat_target"].append(ms_so)
        rep_iqrs["sat_target"].append(iq_so)
        metrics["clique_sat_encode"].append(ms_ce)
        metrics["clique_sat_solve"].append(ms_cs)
        rep_iqrs["clique_sat_solve"].append(iq_cs)
        metrics["clique_sat_full"].append(ms_cf)
        rep_iqrs["clique_sat_full"].append(iq_cf)
        metrics["clique_sat_target"].append(ms_cst)
        rep_iqrs["clique_sat_target"].append(iq_cst)
        kmin_worlds.append(r_km.world_count)
        kfork_worlds.append(r_kf.world_count)
        oracle_resolutions.append(r_or.resolution_count)

        for a, lbl in r_km.labels.items():
            if lbl is not UNDEC:
                decidable_labels += 1
                if base.labels[a] is UNDEC:
                    lost_labels += 1

        if idx < 20:
            encoded = clique_encode_boolean(fw)
            t0 = time.perf_counter()
            cl_labels = sceptical_preferred(encoded)
            metrics["clique_enum"].append((time.perf_counter() - t0) * 1000.0)
            assert {a: cl_labels[a] for a in fw.arguments} == r_km.display_labels

    return {
        "count": count,
        "matched_subset_count": 20,
        "per_hub": _stats(metrics["per_hub"], rep_iqrs["per_hub"]),
        "per_hub_lost_decidable_pct": round(100.0 * lost_labels / max(1, decidable_labels), 2),
        "k_min_e2e": {
            **_stats(metrics["k_min_e2e"], rep_iqrs["k_min_e2e"]),
            "mean_worlds": round(statistics.mean(kmin_worlds), 2),
        },
        "k_min": {
            **_stats(metrics["k_min"], rep_iqrs["k_min"]),
            "mean_worlds": round(statistics.mean(kmin_worlds), 2),
        },
        "k_fork": {
            **_stats(metrics["k_fork"], rep_iqrs["k_fork"]),
            "mean_worlds": round(statistics.mean(kfork_worlds), 2),
        },
        "oracle": {
            **_stats(metrics["oracle"], rep_iqrs["oracle"]),
            "mean_resolutions": round(statistics.mean(oracle_resolutions), 2),
        },
        "sat_full": {
            **_stats(metrics["sat_full"], rep_iqrs["sat_full"]),
            "median_encode_ms": round(statistics.median(metrics["sat_full_encode"]), 3),
            "median_solve_ms": round(statistics.median(metrics["sat_full_solve"]), 3),
        },
        "sat_full_solve": _stats(metrics["sat_full_solve"], rep_iqrs["sat_full_solve"]),
        "sat_target": _stats(metrics["sat_target"], rep_iqrs["sat_target"]),
        "clique_sat_full": {
            **_stats(metrics["clique_sat_full"], rep_iqrs["clique_sat_full"]),
            "median_encode_ms": round(statistics.median(metrics["clique_sat_encode"]), 3),
            "median_solve_ms": round(statistics.median(metrics["clique_sat_solve"]), 3),
        },
        "clique_sat_solve": _stats(metrics["clique_sat_solve"], rep_iqrs["clique_sat_solve"]),
        "clique_sat_target": _stats(metrics["clique_sat_target"], rep_iqrs["clique_sat_target"]),
        "paired_speedup_e2e": {
            "clique_sat_full": _paired_speedup(metrics["clique_sat_full"], metrics["k_min_e2e"]),
            "sat_full": _paired_speedup(metrics["sat_full"], metrics["k_min_e2e"]),
            "oracle": _paired_speedup(metrics["oracle"], metrics["k_min_e2e"]),
        },
        "paired_speedup_prepared": {
            "clique_sat_solve": _paired_speedup(metrics["clique_sat_solve"], metrics["k_min"]),
            "sat_full_solve": _paired_speedup(metrics["sat_full_solve"], metrics["k_min"]),
        },
        "paired_speedup_over_k_min": {
            "clique_sat_full": _paired_speedup(metrics["clique_sat_full"], metrics["k_min"]),
            "sat_full": _paired_speedup(metrics["sat_full"], metrics["k_min"]),
            "oracle": _paired_speedup(metrics["oracle"], metrics["k_min"]),
        },
        "matched_n20": {
            "k_min_e2e": _stats(metrics["k_min_e2e"][:20]),
            "k_min": _stats(metrics["k_min"][:20]),
            "sat_full": _stats(metrics["sat_full"][:20]),
            "sat_full_solve": _stats(metrics["sat_full_solve"][:20]),
            "clique_sat_full": _stats(metrics["clique_sat_full"][:20]),
            "clique_sat_solve": _stats(metrics["clique_sat_solve"][:20]),
            "clique_enum": _stats(metrics["clique_enum"]),
            "paired_speedup_enum_over_k_min_e2e": _paired_speedup(
                metrics["clique_enum"], metrics["k_min_e2e"][:20]
            ),
            "paired_speedup_enum_over_k_min": _paired_speedup(
                metrics["clique_enum"], metrics["k_min"][:20]
            ),
        },
    }


@dataclass
class SerialRow:
    chain_len: int
    k_fork_size: int
    k_min_size: int
    k_fork_worlds: int
    k_min_worlds: int
    k_fork_ms: float
    k_min_e2e_ms: float
    k_min_ms: float
    sat_full_ms: float
    sat_solve_ms: float
    sat_target_ms: float
    clique_sat_full_ms: float
    clique_sat_solve_ms: float
    speedup_kmin_over_kfork: float


def bench_serial_fork_feeders(reps: int) -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    for m in (1, 2, 4, 6, 8, 10):
        fw = make_serial_fork_feeder(m, arity=2)
        base = evaluate(fw)
        kf = compute_fork_set(fw, base)
        km = compute_min_conditioning_set(fw, base)
        t_kmin_e2e, r_e2e = _median_ms(reps, evaluate_conditioned, fw)
        t_kmin, r_kmin = _median_ms(reps, evaluate_conditioned, fw, km)
        t_kfork, r_kfork = _median_ms(reps, evaluate_conditioned, fw, kf)
        assert r_e2e.labels == r_kmin.labels == r_kfork.labels and r_kmin.labels["y"] is OUT
        t_sat_full, _, t_sat_solve, _, _, r_sat = _median_split_ms(reps, evaluate_sat_split, fw)
        assert r_sat == r_kmin.labels
        t_sat_one, _ = _median_ms(reps, evaluate_sat, fw, target="y")
        t_csat, _, t_csat_solve, _, _, r_csat = _median_split_ms(
            reps, evaluate_clique_sat_split, fw
        )
        assert r_csat == r_kmin.display_labels
        rows.append(
            asdict(
                SerialRow(
                    chain_len=m,
                    k_fork_size=len(kf),
                    k_min_size=len(km),
                    k_fork_worlds=r_kfork.world_count,
                    k_min_worlds=r_kmin.world_count,
                    k_fork_ms=round(t_kfork, 3),
                    k_min_e2e_ms=round(t_kmin_e2e, 3),
                    k_min_ms=round(t_kmin, 3),
                    sat_full_ms=round(t_sat_full, 3),
                    sat_solve_ms=round(t_sat_solve, 3),
                    sat_target_ms=round(t_sat_one, 3),
                    clique_sat_full_ms=round(t_csat, 3),
                    clique_sat_solve_ms=round(t_csat_solve, 3),
                    speedup_kmin_over_kfork=round(t_kfork / max(t_kmin_e2e, 1e-6), 1),
                )
            )
        )
    return rows


def bench_read_once_ktt(reps: int) -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    for t in (4, 8, 12, 16, 20):
        fw = make_read_once_ktt(t)
        t_eval, res = _median_ms(reps, evaluate, fw)
        t_e2e, res_e2e = _median_ms(reps, evaluate_conditioned, fw)
        assert is_read_once(fw, res)
        assert compute_min_conditioning_set(fw, res) == frozenset()
        assert res_e2e.labels == res.labels
        t_sat_full, _, t_sat_solve, _, _, r_sat = _median_split_ms(reps, evaluate_sat_split, fw)
        assert r_sat == res.labels
        t_sat_one, _ = _median_ms(reps, evaluate_sat, fw, target="tree0")
        t_csat, _, t_csat_solve, _, _, r_csat = _median_split_ms(
            reps, evaluate_clique_sat_split, fw
        )
        assert r_csat == res.display_labels
        rows.append(
            {
                "t": t,
                "arguments": len(fw.arguments),
                "reliances": len(fw.reliances),
                "treewidth_lower_bound": t,
                "k_min_size": 0,
                "per_hub_exact_ms": round(t_eval, 3),
                "k_min_e2e_ms": round(t_e2e, 3),
                "sat_full_ms": round(t_sat_full, 3),
                "sat_solve_ms": round(t_sat_solve, 3),
                "sat_target_ms": round(t_sat_one, 3),
                "clique_sat_full_ms": round(t_csat, 3),
                "clique_sat_solve_ms": round(t_csat_solve, 3),
            }
        )
    return rows


def bench_diamonds_and_budget(reps: int) -> dict[str, object]:
    scaling: list[dict[str, object]] = []
    for c in (2, 4, 6, 8, 10):
        for pruning in (False, True):
            fw = make_reconvergent_diamonds(c, k=2, upstream_pruning=pruning)
            base = evaluate(fw)
            km = compute_min_conditioning_set(fw, base)
            cand_bound = prod(len(base.hub_states[h].worlds) for h in km)
            t_kmin_e2e, res_e2e = _median_ms(reps, evaluate_conditioned, fw)
            t_kmin, res = _median_ms(reps, evaluate_conditioned, fw, km)
            assert res_e2e.labels == res.labels
            peak_kb: float | None = None
            if c == 10:
                tracemalloc.start()
                evaluate_conditioned(fw)
                _, peak = tracemalloc.get_traced_memory()
                tracemalloc.stop()
                peak_kb = round(peak / 1024.0, 1)
            t_sat_full, _, t_sat_solve, _, _, r_sat = _median_split_ms(
                reps, evaluate_sat_split, fw
            )
            assert r_sat == res.labels
            t_sat_one, _ = _median_ms(reps, evaluate_sat, fw, target=f"y{c - 1}")
            t_csat, _, t_csat_solve, _, _, r_csat = _median_split_ms(
                reps, evaluate_clique_sat_split, fw
            )
            assert r_csat == res.display_labels
            row_d: dict[str, object] = {
                "c": c,
                "k": 2,
                "pruning": pruning,
                "k_min_size": len(km),
                "candidate_bound": cand_bound,
                "admissible_worlds": res.world_count,
                "k_min_e2e_ms": round(t_kmin_e2e, 3),
                "k_min_ms": round(t_kmin, 3),
                "sat_full_ms": round(t_sat_full, 3),
                "sat_solve_ms": round(t_sat_solve, 3),
                "sat_target_ms": round(t_sat_one, 3),
                "clique_sat_full_ms": round(t_csat, 3),
                "clique_sat_solve_ms": round(t_csat_solve, 3),
            }
            if peak_kb is not None:
                row_d["k_min_peak_kb"] = peak_kb
            scaling.append(row_d)

    fw_b = make_reconvergent_diamonds(8, k=2, upstream_pruning=False)
    exact_b = evaluate_conditioned(fw_b)
    decidable_targets = [f"y{i}" for i in range(8)]
    assert all(exact_b.labels[y] is OUT for y in decidable_targets)
    budget_curve: list[dict[str, object]] = []
    for limit in (0, 2, 4, 8, 16, 32, 64, 128, 256):
        t_ms, capped = _median_ms(reps, evaluate_conditioned, fw_b, max_worlds=limit)
        recovered = sum(capped.labels[y] is OUT for y in decidable_targets)
        budget_curve.append(
            {
                "max_worlds": limit,
                "used_hubs": len(capped.conditioning_set),
                "worlds": capped.world_count,
                "targets_decided": recovered,
                "targets_total": len(decidable_targets),
                "ms": round(t_ms, 3),
            }
        )
    return {"scaling": scaling, "budget_curve": budget_curve}


def bench_clinical_scenarios(reps: int) -> list[dict[str, object]]:
    """Measure conditioning complexity and matched runtimes on 8 stylised clinical scenarios."""
    rows: list[dict[str, object]] = []
    for sc in all_clinical_scenarios():
        fw = sc.framework
        t_base, base = _median_ms(reps, evaluate, fw)
        kf = compute_fork_set(fw, base)
        km = compute_min_conditioning_set(fw, base)
        t_kmin_e2e, r_e2e = _median_ms(reps, evaluate_conditioned, fw)
        t_kmin, r_kmin = _median_ms(reps, evaluate_conditioned, fw, km)
        t_kfork, r_kfork = _median_ms(reps, evaluate_conditioned, fw, kf)
        assert r_e2e.labels == r_kmin.labels == r_kfork.labels
        oracle = evaluate_oracle(fw)
        assert r_kmin.labels == oracle.labels

        lost = sum(
            1 for a, lbl in r_kmin.labels.items() if lbl is not UNDEC and base.labels[a] is UNDEC
        )
        has_wsum = any(g.template is DependencyTemplate.WSUM for g in fw.gates)
        sat_full_ms: float | None = None
        sat_solve_ms: float | None = None
        if not has_wsum:
            t_sf, _, t_ss, _, _, r_sf = _median_split_ms(reps, evaluate_sat_split, fw)
            assert r_sf == r_kmin.labels
            sat_full_ms = round(t_sf, 3)
            sat_solve_ms = round(t_ss, 3)

        clique_sat_ms: float | None = None
        clique_sat_solve_ms: float | None = None
        if sc.boolean_only:
            t_cs, _, t_css, _, _, r_cs = _median_split_ms(reps, evaluate_clique_sat_split, fw)
            assert r_cs == r_kmin.display_labels
            clique_sat_ms = round(t_cs, 3)
            clique_sat_solve_ms = round(t_css, 3)

        rows.append(
            {
                "scenario": sc.name,
                "arguments": len(fw.arguments),
                "hubs": len(fw.hubs),
                "gates": len(fw.gates),
                "k_fork_size": len(kf),
                "k_min_size": len(km),
                "worlds": r_kmin.world_count,
                "resolutions": oracle.resolution_count,
                "per_hub_lost_labels": lost,
                "per_hub_ms": round(t_base, 3),
                "k_min_e2e_ms": round(t_kmin_e2e, 3),
                "k_min_ms": round(t_kmin, 3),
                "sat_full_ms": sat_full_ms,
                "sat_solve_ms": sat_solve_ms,
                "clique_sat_ms": clique_sat_ms,
                "clique_sat_solve_ms": clique_sat_solve_ms,
            }
        )
    return rows


def bench_incremental_replay(reps: int) -> list[dict[str, object]]:
    """Measure per-move admission, K_min recomputation, exact eval, and explanation across histories."""
    rows: list[dict[str, object]] = []
    for sc, steps in all_clinical_scenario_histories():
        admit_times: list[float] = []
        kmin_id_times: list[float] = []
        eval_times: list[float] = []
        explain_times: list[float] = []
        total_step_times: list[float] = []
        prev_km: frozenset[str] = frozenset()
        km_changes = 0
        max_km = 0

        for step in steps:
            t_admit, fw_after = _median_ms(reps, step.replay_fn)
            assert fw_after == step.after

            def _identify(fw: DeCAF = fw_after) -> tuple[frozenset[str], object]:
                b = evaluate(fw)
                return compute_min_conditioning_set(fw, b), b

            t_id, (km, _) = _median_ms(reps, _identify)
            if km != prev_km:
                km_changes += 1
                prev_km = km
            max_km = max(max_km, len(km))

            t_eval, res = _median_ms(reps, evaluate_conditioned, fw_after, km, trace=True)
            t_exp = 0.0
            if sc.target in fw_after.arguments:
                t_exp, _ = _median_ms(reps, explain, fw_after, res, sc.target)

            admit_times.append(t_admit)
            kmin_id_times.append(t_id)
            eval_times.append(t_eval)
            explain_times.append(t_exp)
            total_step_times.append(t_admit + t_id + t_eval + t_exp)

        rows.append(
            {
                "scenario": sc.name,
                "moves": len(steps),
                "k_min_changes": km_changes,
                "max_k_min_size": max_km,
                "median_admit_ms": round(statistics.median(admit_times), 3),
                "median_kmin_id_ms": round(statistics.median(kmin_id_times), 3),
                "median_eval_ms": round(statistics.median(eval_times), 3),
                "median_explain_ms": round(
                    statistics.median([t for t in explain_times if t > 0] or [0.0]), 3
                ),
                "median_total_step_ms": round(statistics.median(total_step_times), 3),
                "max_total_step_ms": round(max(total_step_times), 3),
                "cumulative_history_ms": round(sum(total_step_times), 2),
            }
        )
    return rows


def _make_large_online_workload(
    base_args: int, online_moves: int, seed: int
) -> tuple[list[MoveEvent], list[MoveEvent], str]:
    """Build a structured multi-pathway DeCAF of ~base_args arguments + online move stream.

    Constructs 2 rival dependency hubs, 4 choice hubs (with 1 coupled diamond giving
    |K_min| = 1..2), and multi-level reply trees (strict replies, mutual-rebut clusters,
    and emitter reliances), followed by a mixed stream of `online_moves` append-only edits
    (75% local replies/mutual rebuts, 15% hub-option challenges, 10% structural moves).
    """
    rng = random.Random(seed + base_args)
    setup: list[MoveEvent] = [
        MoveEvent("dependency", "d0", hub_id="D0", hub_type="fact"),
        MoveEvent("rival", "d0_r", hub_id="D0", beta_value=False, exhaustiveness_id="eD0"),
        MoveEvent("dependency", "d1", hub_id="D1", hub_type="fact"),
        MoveEvent("rival", "d1_r", hub_id="D1", beta_value=False, exhaustiveness_id="eD1"),
        MoveEvent("option", "h0_0", hub_id="H0", hub_type="action"),
        MoveEvent("option", "h0_1", hub_id="H0", exhaustiveness_id="eH0"),
        MoveEvent("option", "h1_0", hub_id="H1", hub_type="action"),
        MoveEvent("option", "h1_1", hub_id="H1", exhaustiveness_id="eH1"),
        MoveEvent("option", "h2_0", hub_id="H2", hub_type="action"),
        MoveEvent("option", "h2_1", hub_id="H2", exhaustiveness_id="eH2"),
        MoveEvent("option", "h3_0", hub_id="H3", hub_type="action"),
        MoveEvent("option", "h3_1", hub_id="H3", exhaustiveness_id="eH3"),
        MoveEvent("reply", "root_dec"),
        MoveEvent("reply", "side_dec_a"),
        MoveEvent("reply", "side_dec_b"),
        MoveEvent(
            "gate",
            "g_h0_a",
            target_id="root_dec",
            edge_kind="attack",
            spec=Gate("g_h0_a", HubTemplate.ALL, "H0", {"h0_0": True, "h0_1": False}),
        ),
        MoveEvent(
            "gate",
            "g_h0_b",
            target_id="root_dec",
            edge_kind="attack",
            spec=Gate("g_h0_b", HubTemplate.ALL, "H0", {"h0_0": False, "h0_1": "D0"}),
        ),
        MoveEvent(
            "gate",
            "g_h1",
            target_id="side_dec_a",
            edge_kind="reliance",
            spec=Gate("g_h1", HubTemplate.ALL, "H1", {"h1_0": True, "h1_1": "D1"}),
        ),
        MoveEvent(
            "gate",
            "g_h2",
            target_id="side_dec_b",
            edge_kind="attack",
            spec=Gate("g_h2", HubTemplate.ALL, "H2", {"h2_0": True, "h2_1": False}),
        ),
        MoveEvent(
            "gate",
            "g_dep",
            target_id="h3_0",
            edge_kind="attack",
            spec=Gate("g_dep", DependencyTemplate.DEP_ANY, dependencies=("D0", "D1")),
        ),
    ]
    # Populate reply forest across the decision roots and side branches up to ~base_args.
    reply_pool = ["root_dec", "side_dec_a", "side_dec_b", "h1_0", "h2_0", "h3_1"]
    side_roots: list[str] = []
    n_side_trees = max(6, base_args // 25)
    for t in range(n_side_trees):
        r = f"t{t}_root"
        setup.append(MoveEvent("reply", r, reliances=("D0",) if t % 3 == 0 else ()))
        side_roots.append(r)
        reply_pool.append(r)

    idx = 0
    while len(setup) < base_args - 6:
        parent = rng.choice(reply_pool)
        arg = f"b_{idx}"
        idx += 1
        mutual = rng.random() < 0.22
        rels = (rng.choice(("D0", "D1")),) if rng.random() < 0.08 else ()
        setup.append(MoveEvent("reply", arg, target_id=parent, mutual=mutual, reliances=rels))
        reply_pool.append(arg)

    # Build online move stream of `online_moves` edits.
    stream: list[MoveEvent] = []
    hub_targets = ["d0", "d1", "h0_0", "h1_1", "h2_1", "h3_1"]
    extra_opt_idx = 0
    extra_gate_idx = 0
    for step in range(online_moves):
        roll = rng.random()
        if roll < 0.75:
            parent = rng.choice(reply_pool)
            arg = f"m_{step}"
            mutual = rng.random() < 0.25
            stream.append(MoveEvent("reply", arg, target_id=parent, mutual=mutual))
            reply_pool.append(arg)
        elif roll < 0.90:
            parent = rng.choice(hub_targets)
            arg = f"mc_{step}"
            mutual = rng.random() < 0.3
            stream.append(MoveEvent("reply", arg, target_id=parent, mutual=mutual))
        elif roll < 0.95:
            opt = f"h3_opt_{extra_opt_idx}"
            extra_opt_idx += 1
            stream.append(MoveEvent("option", opt, hub_id="H3"))
            hub_targets.append(opt)
        else:
            gid = f"gm_{extra_gate_idx}"
            extra_gate_idx += 1
            tgt = rng.choice(side_roots)
            stream.append(
                MoveEvent(
                    "gate",
                    gid,
                    target_id=tgt,
                    edge_kind="attack",
                    spec=Gate(gid, HubTemplate.ALL, "H2", {"h2_0": True, "h2_1": False}),
                )
            )
    return setup, stream, "root_dec"


def _make_growing_diamond_stages(max_c: int = 8) -> list[tuple[int, list[MoveEvent], str]]:
    """Build incremental move stages growing coupled unpruned diamonds c = 1..max_c."""
    stages: list[tuple[int, list[MoveEvent], str]] = []
    for i in range(max_c):
        evs: list[MoveEvent] = [
            MoveEvent("option", f"x{i}_0", hub_id=f"H{i}", hub_type="choice"),
            MoveEvent("option", f"x{i}_1", hub_id=f"H{i}", exhaustiveness_id=f"e{i}"),
            MoveEvent("reply", f"y{i}"),
            MoveEvent(
                "gate",
                f"g{i}_0",
                target_id=f"y{i}",
                edge_kind="attack",
                spec=Gate(f"g{i}_0", HubTemplate.ALL, f"H{i}", {f"x{i}_0": True, f"x{i}_1": False}),
            ),
            MoveEvent(
                "gate",
                f"g{i}_1",
                target_id=f"y{i}",
                edge_kind="attack",
                spec=Gate(f"g{i}_1", HubTemplate.ALL, f"H{i}", {f"x{i}_0": False, f"x{i}_1": True}),
            ),
        ]
        if i > 0:
            evs.append(
                MoveEvent(
                    "gate",
                    f"couple{i - 1}",
                    target_id=f"y{i}",
                    edge_kind="attack",
                    spec=Gate(
                        f"couple{i - 1}",
                        HubTemplate.ALL,
                        f"H{i - 1}",
                        {f"x{i - 1}_0": True, f"x{i - 1}_1": False},
                    ),
                )
            )
        # Add 3 local replies on y{i} to reflect deliberation around each newly coupled diamond.
        evs.extend(
            (
                MoveEvent("reply", f"r{i}_0", target_id=f"y{i}"),
                MoveEvent("reply", f"r{i}_1", target_id=f"r{i}_0"),
                MoveEvent("reply", f"r{i}_2", target_id=f"r{i}_1", mutual=True),
            )
        )
        stages.append((i + 1, evs, f"y{i}"))
    return stages


def _time_stream_methods(
    setup: list[MoveEvent],
    stream: list[MoveEvent],
    target: str,
    reps: int,
    *,
    include_from_scratch_sat: bool = False,
) -> dict[str, object]:
    """Run 1 warm-up + `reps` timed replays of `stream` after `setup`, asserting 0 discrepancies."""
    # Pre-build setup framework once (excluded from online stream timing).
    fw0 = DeCAF()
    for ev in setup:
        fw0 = apply_move(fw0, ev)

    # First verify 100% label agreement on every move in `stream` (also acts as warm-up).
    inc_check = IncrementalEvaluator(fw0)
    fw_check = fw0
    has_wsum = any(
        (ev.spec is not None and ev.spec.template is DependencyTemplate.WSUM)
        for ev in (*setup, *stream)
    )
    sat_aff_check = None if has_wsum else IncrementalDeCAFSAT()
    sat_tgt_check = None if has_wsum else IncrementalDeCAFSAT()
    try:
        if sat_aff_check is not None and sat_tgt_check is not None:
            for ev in setup:
                sat_aff_check.apply_move(ev, query_mode="none")
                sat_tgt_check.apply_move(ev, query_mode="none")
            # Populate initial label cache for affected-cone check.
            for a in sat_aff_check.arg_var:
                sat_aff_check._query_arg(a)
        total_clusters = 0
        total_macro = 0
        kmin_recomps = 0
        sat_queried_total = 0
        for ev in stream:
            fw_check = apply_move(fw_check, ev)
            ref = evaluate_conditioned(fw_check)
            upd = inc_check.apply_move(ev)
            got = inc_check.result()
            assert dict(got.labels) == dict(ref.labels)
            total_clusters += upd.clusters_visited
            total_macro += upd.macro_vertices_visited
            kmin_recomps += int(upd.k_min_recomputed)
            if sat_aff_check is not None and sat_tgt_check is not None:
                sat_queried_total += sat_aff_check.apply_move(ev, query_mode="affected")
                assert sat_aff_check.labels == dict(ref.labels)
                sat_tgt_check.apply_move(ev, query_mode="target", target=target)
                if target in ref.labels:
                    assert sat_tgt_check.labels[target] is ref.labels[target]
    finally:
        if sat_aff_check is not None:
            sat_aff_check.close()
        if sat_tgt_check is not None:
            sat_tgt_check.close()

    # Measure `reps` timed replays.
    inc_cum: list[float] = []
    inc_meds: list[float] = []
    fs_cum: list[float] = []
    fs_meds: list[float] = []
    fs_sat_cum: list[float] = []
    fs_sat_meds: list[float] = []
    sat_aff_cum: list[float] = []
    sat_aff_meds: list[float] = []
    sat_tgt_cum: list[float] = []
    sat_tgt_meds: list[float] = []

    for _ in range(reps):
        # 1. Incremental DeCAF
        inc_ev = IncrementalEvaluator(fw0)
        step_ms: list[float] = []
        for ev in stream:
            t0 = time.perf_counter()
            inc_ev.apply_move(ev)
            step_ms.append((time.perf_counter() - t0) * 1000.0)
        inc_cum.append(sum(step_ms))
        inc_meds.append(statistics.median(step_ms))

        # 2. From-scratch DeCAF (stateless apply_move + evaluate_conditioned)
        fw_cur = fw0
        step_ms = []
        for ev in stream:
            t0 = time.perf_counter()
            fw_cur = apply_move(fw_cur, ev)
            evaluate_conditioned(fw_cur)
            step_ms.append((time.perf_counter() - t0) * 1000.0)
        fs_cum.append(sum(step_ms))
        fs_meds.append(statistics.median(step_ms))

        if not has_wsum:
            # 3. Persistent Incremental SAT (affected-cone all-args)
            with IncrementalDeCAFSAT() as sat_aff:
                for ev in setup:
                    sat_aff.apply_move(ev, query_mode="none")
                step_ms = []
                for ev in stream:
                    t0 = time.perf_counter()
                    sat_aff.apply_move(ev, query_mode="affected")
                    step_ms.append((time.perf_counter() - t0) * 1000.0)
            sat_aff_cum.append(sum(step_ms))
            sat_aff_meds.append(statistics.median(step_ms))

            # 4. Persistent Incremental SAT (single target)
            with IncrementalDeCAFSAT() as sat_tgt:
                for ev in setup:
                    sat_tgt.apply_move(ev, query_mode="none")
                step_ms = []
                for ev in stream:
                    t0 = time.perf_counter()
                    sat_tgt.apply_move(ev, query_mode="target", target=target)
                    step_ms.append((time.perf_counter() - t0) * 1000.0)
            sat_tgt_cum.append(sum(step_ms))
            sat_tgt_meds.append(statistics.median(step_ms))

            # 5. Optional from-scratch SAT
            if include_from_scratch_sat:
                fw_cur = fw0
                step_ms = []
                for ev in stream:
                    t0 = time.perf_counter()
                    fw_cur = apply_move(fw_cur, ev)
                    evaluate_sat(fw_cur)
                    step_ms.append((time.perf_counter() - t0) * 1000.0)
                fs_sat_cum.append(sum(step_ms))
                fs_sat_meds.append(statistics.median(step_ms))

    med_inc_cum = statistics.median(inc_cum)
    med_fs_cum = statistics.median(fs_cum)
    out: dict[str, object] = {
        "moves": len(stream),
        "final_arguments": len(fw_check.arguments),
        "mean_clusters_visited": round(total_clusters / max(1, len(stream)), 2),
        "mean_macro_visited": round(total_macro / max(1, len(stream)), 2),
        "k_min_recomputes": kmin_recomps,
        "from_scratch_decaf_cum_ms": round(med_fs_cum, 3),
        "from_scratch_decaf_med_ms": round(statistics.median(fs_meds), 3),
        "incremental_decaf_cum_ms": round(med_inc_cum, 3),
        "incremental_decaf_med_ms": round(statistics.median(inc_meds), 3),
        "speedup_vs_from_scratch_decaf": round(med_fs_cum / max(med_inc_cum, 1e-6), 2),
    }
    if not has_wsum:
        med_sat_aff = statistics.median(sat_aff_cum)
        med_sat_tgt = statistics.median(sat_tgt_cum)
        out.update(
            {
                "mean_sat_affected_args": round(sat_queried_total / max(1, len(stream)), 2),
                "incremental_sat_affected_cum_ms": round(med_sat_aff, 3),
                "incremental_sat_affected_med_ms": round(statistics.median(sat_aff_meds), 3),
                "incremental_sat_target_cum_ms": round(med_sat_tgt, 3),
                "incremental_sat_target_med_ms": round(statistics.median(sat_tgt_meds), 3),
                "speedup_vs_inc_sat_affected": round(med_sat_aff / max(med_inc_cum, 1e-6), 2),
                "speedup_vs_inc_sat_target": round(med_sat_tgt / max(med_inc_cum, 1e-6), 2),
            }
        )
        if include_from_scratch_sat:
            med_fs_sat = statistics.median(fs_sat_cum)
            out.update(
                {
                    "from_scratch_sat_cum_ms": round(med_fs_sat, 3),
                    "from_scratch_sat_med_ms": round(statistics.median(fs_sat_meds), 3),
                    "speedup_vs_from_scratch_sat": round(med_fs_sat / max(med_inc_cum, 1e-6), 2),
                }
            )
    else:
        out.update(
            {
                "mean_sat_affected_args": None,
                "incremental_sat_affected_cum_ms": None,
                "incremental_sat_affected_med_ms": None,
                "incremental_sat_target_cum_ms": None,
                "incremental_sat_target_med_ms": None,
                "speedup_vs_inc_sat_affected": None,
                "speedup_vs_inc_sat_target": None,
            }
        )
        if include_from_scratch_sat:
            out.update(
                {
                    "from_scratch_sat_cum_ms": None,
                    "from_scratch_sat_med_ms": None,
                    "speedup_vs_from_scratch_sat": None,
                }
            )
    return out


def bench_incremental_vs_sat(seed: int, reps: int) -> dict[str, object]:
    """Benchmark IncrementalEvaluator vs. persistent activation-literal CaDiCaL195 SAT."""
    # Suite A: 8 clinical guideline histories (183 moves total; 7 SAT-encodable = 155 moves).
    clinical_rows: list[dict[str, object]] = []
    for sc, steps in all_clinical_scenario_histories():
        evs = [s.event for s in steps]
        row = _time_stream_methods([], evs, sc.target, reps, include_from_scratch_sat=True)
        clinical_rows.append({"scenario": sc.name, **row})

    # Suite B: Large-scale growing multi-pathway forests (N = 100, 300, 1000; 60 moves each).
    forest_rows: list[dict[str, object]] = []
    for n_base in (100, 300, 1000):
        setup, stream, target = _make_large_online_workload(n_base, online_moves=60, seed=seed)
        row = _time_stream_methods(setup, stream, target, reps, include_from_scratch_sat=False)
        forest_rows.append({"base_arguments": n_base, **row})

    # Suite C: Adversarial growing coupled diamonds (c = 1..8) showing exact SAT crossover.
    stages = _make_growing_diamond_stages(max_c=8)
    diamond_rows: list[dict[str, object]] = []
    prefix: list[MoveEvent] = []
    for c, stage_evs, target in stages:
        if c in (1, 2, 4, 6, 8):
            row = _time_stream_methods(
                prefix, stage_evs, target, reps, include_from_scratch_sat=False
            )
            diamond_rows.append({"c": c, "worlds": 1 << c, **row})
        prefix = [*prefix, *stage_evs]

    return {
        "clinical_histories": clinical_rows,
        "large_scale_forests": forest_rows,
        "adversarial_growing_diamonds": diamond_rows,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Run DeCAF benchmarks.")
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--reps", type=int, default=5)
    parser.add_argument("--output", type=Path, default=None)
    args = parser.parse_args()

    results = {
        "seed": args.seed,
        "environment": environment_info(args.reps),
        "corpus_profile": profile_theorem2_corpus(),
        "head_to_head": bench_head_to_head(args.seed, count=80, reps=args.reps),
        "serial_fork_feeders": bench_serial_fork_feeders(args.reps),
        "read_once_ktt": bench_read_once_ktt(args.reps),
        "diamonds": bench_diamonds_and_budget(args.reps),
        "clinical_scenarios": bench_clinical_scenarios(args.reps),
        "incremental_replay": bench_incremental_replay(args.reps),
        "incremental_vs_sat": bench_incremental_vs_sat(args.seed, args.reps),
    }
    payload = json.dumps(results, indent=2)
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(payload + "\n", encoding="utf-8")
    print(payload)


if __name__ == "__main__":
    main()
