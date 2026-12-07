"""Reproducible verification-profile and performance benchmarks for DeCAF.

Measures:
  1. Structural profile of the 5,700-framework Theorem 2 differential corpus.
  2. Comparative runtime & precision across: per-hub (evaluate), K_min, K_fork,
     exhaustive resolution oracle, incremental SAT (PySAT CaDiCaL195), and
     whole-graph clique preferred extensions (on small Boolean instances).
  3. Adversarial and structured scaling families:
     - Serial fork-feeders (exponential savings of K_min over K_fork)
     - High-treewidth read-once bipartite grids K_{t,t} (c = 0, tw >= t)
     - Overlapping reconvergent diamond chains (scaling c and k, pruning,
       and pass-budget anytime precision curves).
"""

from __future__ import annotations

import argparse
import json
import random
import statistics
import sys
import time
from collections import Counter
from dataclasses import asdict, dataclass
from itertools import combinations, permutations
from math import prod
from pathlib import Path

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
    compute_min_conditioning_set,
    evaluate,
    evaluate_conditioned,
    evaluate_oracle,
    is_read_once,
    sceptical_preferred,
    validate,
)

try:
    from pysat.solvers import Cadical195
except ImportError:  # pragma: no cover
    Cadical195 = None  # type: ignore[assignment,misc]

IN, OUT, UNDEC = Label.IN, Label.OUT, Label.UNDEC
BOOLEAN_DEP = (
    DependencyTemplate.DEP_ALL,
    DependencyTemplate.DEP_ANY,
    DependencyTemplate.DEP_NONE,
)
RES_HUB = (HubTemplate.ALL, HubTemplate.PRESENCE, HubTemplate.ABSENCE, HubTemplate.ABSENCE_V)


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

    # Mutual rebut orientations
    orient: dict[tuple[str, str], int] = {}
    for edge in framework.attacks:
        if edge.mutual and edge.source < edge.target:
            orient[(edge.source, edge.target)] = cnf.var()

    # Gate template values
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
                    # Exact DP for sum(dep_lits) >= t
                    prev: list[int | None] = [None] * (t + 1)
                    for x in dep_lits:
                        curr: list[int | None] = [None] * (t + 1)
                        for j in range(1, t + 1):
                            if j == 1:
                                curr[j] = x if prev[1] is None else cnf.add_or([prev[1], x])
                            else:
                                with_x = None if prev[j - 1] is None else cnf.add_and([prev[j - 1], x])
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

    # Reinstatement equation for each argument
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


def evaluate_sat(
    framework: DeCAF, *, target: str | None = None
) -> dict[str, Label]:
    """Exact sceptical evaluation via incremental CDCL SAT (CaDiCaL195)."""
    if Cadical195 is None:
        raise RuntimeError("python-sat is not installed (install with `pip install -e '.[bench]'`)")
    clauses, arg_var = encode_decaf_cnf(framework)
    targets = [target] if target is not None else sorted(framework.arguments)
    out: dict[str, Label] = {}
    with Cadical195(bootstrap_with=clauses) as solver:
        for a in targets:
            v = arg_var[a]
            can_in = solver.solve(assumptions=[v])
            can_out = solver.solve(assumptions=[-v])
            if can_in and not can_out:
                out[a] = IN
            elif can_out and not can_in:
                out[a] = OUT
            else:
                out[a] = UNDEC
    return out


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


# ---------------------------------------------------------------------------
# Structured / adversarial graph family generators
# ---------------------------------------------------------------------------


def make_serial_fork_feeder(chain_len: int, arity: int = 2) -> DeCAF:
    """Chain of `chain_len` single-wire hubs feeding a reconvergent fork hub H_f.

    Every hub in the chain belongs to K_fork (|K_fork| = chain_len + 1),
    whereas K_min = {H_f} (size 1, only `arity` worlds instead of `arity^(chain_len+1)`).
    """
    fw = add_reply(DeCAF(), "y")
    for i in range(chain_len):
        h = f"C{i}"
        for j in range(arity):
            fw = add_option(
                fw, h, f"c{i}_{j}", hub_type="choice", exhaustiveness_id=f"ec{i}" if j == 1 else None
            )
    for j in range(arity):
        fw = add_option(
            fw, "Hf", f"f_{j}", hub_type="choice", exhaustiveness_id="ef" if j == 1 else None
        )
    # Single-wire chain: C0 -> C1_0 -> ... -> Hf_0
    for i in range(chain_len):
        src = f"C{i}"
        target = f"c{i + 1}_0" if i + 1 < chain_len else "f_0"
        beta = {f"c{i}_{j}": (j == 0) for j in range(arity)}
        fw = add_gate(fw, f"link{i}", target, "attack", Gate(f"link{i}", HubTemplate.ALL, src, beta))
    # Parallel reconvergent gates from Hf into y (making y = OUT across all options of Hf)
    for j in range(arity):
        beta = {f"f_{r}": (r == j) for r in range(arity)}
        fw = add_gate(fw, f"fork{j}", "y", "attack", Gate(f"fork{j}", HubTemplate.ALL, "Hf", beta))
    return fw


def make_read_once_ktt(t: int) -> DeCAF:
    """Complete bipartite read-once emission K_{t,t}: c = 0, treewidth >= t."""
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
    """Chain of `c` overlapping reconvergent hubs of arity `k`.

    Each hub H_i has two complementary gates attacking a shared target y_i
    (so per-hub leaves y_i UNDEC while exact conditioning decides y_i = OUT),
    plus a coupling gate from H_i to H_{i+1}'s first option so all c hubs lie
    in one overlapping cone.
    """
    fw = DeCAF()
    for i in range(c):
        h = f"H{i}"
        for j in range(k):
            fw = add_option(
                fw, h, f"x{i}_{j}", hub_type="choice", exhaustiveness_id=f"e{i}" if j == 1 else None
            )
        fw = add_reply(fw, f"y{i}")
        for j in range(k):
            beta = {f"x{i}_{r}": (r == j) for r in range(k)}
            fw = add_gate(fw, f"g{i}_{j}", f"y{i}", "attack", Gate(f"g{i}_{j}", HubTemplate.ALL, h, beta))
    for i in range(c - 1):
        # Couple H_i into H_{i+1}: when upstream_pruning=True, option 0 of H_i eliminates
        # options 1..k-1 of H_{i+1}, creating real prefix pruning.
        if upstream_pruning:
            beta = {f"x{i}_{r}": (r == 0) for r in range(k)}
            for j in range(1, k):
                fw = add_gate(
                    fw,
                    f"prune{i}_{j}",
                    f"x{i + 1}_{j}",
                    "attack",
                    Gate(f"prune{i}_{j}", HubTemplate.ALL, f"H{i}", beta),
                )
        else:
            beta = {f"x{i}_{r}": (r == 0) for r in range(k)}
            fw = add_gate(
                fw,
                f"couple{i}",
                f"y{i + 1}",
                "attack",
                Gate(f"couple{i}", HubTemplate.ALL, f"H{i}", beta),
            )
    return fw


def make_mixed_reconvergent_sample(rng: random.Random, n_hubs: int = 3) -> DeCAF:
    """Seeded random Boolean reconvergent DeCAF for head-to-head solver comparison."""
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

    # Boolean dependency gate (may include rival hub R)
    dep_inputs = rng.choice((("D0", "D1"), ("D0", "R"), ("D0", "D1", "R")))
    fw = add_gate(
        fw,
        "dep_g",
        rng.choice(("y", "o", "u")),
        rng.choice(("attack", "reliance")),
        Gate("dep_g", rng.choice(BOOLEAN_DEP), dependencies=dep_inputs),
    )

    # Reconvergent hub feeds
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
        beta2 = {opt: (not v if isinstance(v, bool) else rng.choice((True, False))) for opt, v in beta1.items()}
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


def _time_ms(fn, *args, **kwargs) -> tuple[float, object]:
    t0 = time.perf_counter()
    res = fn(*args, **kwargs)
    return (time.perf_counter() - t0) * 1000.0, res


def profile_theorem2_corpus() -> dict[str, object]:
    """Profile the exact 5,700-framework differential corpus from tests/test_theorem2.py."""
    tests_dir = Path(__file__).resolve().parent.parent / "tests"
    sys.path.insert(0, str(tests_dir))
    import test_theorem2 as t2  # type: ignore[import-not-found]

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
    gate_template_counts: Counter[str] = Counter()

    samples: list[DeCAF] = []
    for seed, count in ((2001, 480), (2002, 5100)):
        rng = random.Random(seed)
        for i in range(count):
            samples.append(t2._sample(rng, i))
    rng_chain = random.Random(2003)
    for _ in range(120):
        samples.append(t2._chained_sample(rng_chain))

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
                if base.labels[a] is UNDEC:
                    total_lost_undec += 1

    return {
        "total_frameworks": len(samples),
        "arguments": {"min": min(arg_counts), "mean": round(statistics.mean(arg_counts), 2), "max": max(arg_counts)},
        "hubs": {"min": min(hub_counts), "mean": round(statistics.mean(hub_counts), 2), "max": max(hub_counts)},
        "edges": {"min": min(edge_counts), "mean": round(statistics.mean(edge_counts), 2), "max": max(edge_counts)},
        "gates": {"min": min(gate_counts), "mean": round(statistics.mean(gate_counts), 2), "max": max(gate_counts)},
        "mutual_pairs_mean": round(statistics.mean(mutual_counts), 2),
        "rival_hubs_mean": round(statistics.mean(rival_hub_counts), 2),
        "challenged_exhaustiveness_hubs": challenged_eps,
        "undefined_value_links_total": undef_links,
        "gate_templates": dict(sorted(gate_template_counts.items())),
        "k_fork_size_distribution": dict(sorted(k_fork_sizes.items())),
        "k_min_size_distribution": dict(sorted(k_min_sizes.items())),
        "nonempty_k_fork_count": nonempty_fork,
        "strict_savings_count": strict_savings,
        "strict_savings_among_nonempty_fork_pct": round(100.0 * strict_savings / max(1, nonempty_fork), 2),
        "baseline_imprecise_frameworks": imprecise_baseline,
        "baseline_imprecise_frameworks_pct": round(100.0 * imprecise_baseline / len(samples), 2),
        "baseline_lost_decidable_labels_pct": round(100.0 * total_lost_undec / max(1, total_decidable), 2),
    }


@dataclass
class SerialRow:
    chain_len: int
    k_fork_size: int
    k_min_size: int
    k_fork_worlds: int
    k_min_worlds: int
    k_fork_ms: float
    k_min_ms: float
    sat_full_ms: float
    sat_target_ms: float
    speedup_kmin_over_kfork: float


def bench_serial_fork_feeders() -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    for m in (1, 2, 4, 6, 8, 10):
        fw = make_serial_fork_feeder(m, arity=2)
        base = evaluate(fw)
        kf = compute_fork_set(fw, base)
        km = compute_min_conditioning_set(fw, base)
        t_kmin, r_kmin = _time_ms(evaluate_conditioned, fw, km)
        t_kfork, r_kfork = _time_ms(evaluate_conditioned, fw, kf)
        assert r_kmin.labels == r_kfork.labels  # type: ignore[attr-defined]
        assert r_kmin.labels["y"] is OUT  # type: ignore[attr-defined]
        t_sat_full, r_sat = _time_ms(evaluate_sat, fw)
        assert r_sat == r_kmin.labels  # type: ignore[attr-defined]
        t_sat_one, _ = _time_ms(evaluate_sat, fw, target="y")
        rows.append(
            asdict(
                SerialRow(
                    chain_len=m,
                    k_fork_size=len(kf),
                    k_min_size=len(km),
                    k_fork_worlds=r_kfork.world_count,  # type: ignore[attr-defined]
                    k_min_worlds=r_kmin.world_count,  # type: ignore[attr-defined]
                    k_fork_ms=round(t_kfork, 3),
                    k_min_ms=round(t_kmin, 3),
                    sat_full_ms=round(t_sat_full, 3),
                    sat_target_ms=round(t_sat_one, 3),
                    speedup_kmin_over_kfork=round(t_kfork / max(t_kmin, 1e-6), 1),
                )
            )
        )
    return rows


def bench_read_once_ktt() -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    for t in (4, 8, 12, 16, 20):
        fw = make_read_once_ktt(t)
        t_eval, res = _time_ms(evaluate, fw)
        assert is_read_once(fw, res)  # type: ignore[arg-type]
        assert compute_min_conditioning_set(fw, res) == frozenset()  # type: ignore[arg-type]
        t_sat_full, r_sat = _time_ms(evaluate_sat, fw)
        assert r_sat == res.labels  # type: ignore[attr-defined]
        t_sat_one, _ = _time_ms(evaluate_sat, fw, target="tree0")
        rows.append(
            {
                "t": t,
                "arguments": len(fw.arguments),
                "reliances": len(fw.reliances),
                "treewidth_lower_bound": t,
                "k_min_size": 0,
                "per_hub_exact_ms": round(t_eval, 3),
                "sat_full_ms": round(t_sat_full, 3),
                "sat_target_ms": round(t_sat_one, 3),
            }
        )
    return rows


def bench_diamonds_and_budget() -> dict[str, object]:
    scaling: list[dict[str, object]] = []
    for c in (2, 4, 6, 8, 10):
        for pruning in (False, True):
            fw = make_reconvergent_diamonds(c, k=2, upstream_pruning=pruning)
            base = evaluate(fw)
            km = compute_min_conditioning_set(fw, base)
            cand_bound = prod(len(base.hub_states[h].worlds) for h in km)
            t_kmin, res = _time_ms(evaluate_conditioned, fw, km)
            t_sat_full, r_sat = _time_ms(evaluate_sat, fw)
            assert r_sat == res.labels  # type: ignore[attr-defined]
            t_sat_one, _ = _time_ms(evaluate_sat, fw, target=f"y{c - 1}")
            scaling.append(
                {
                    "c": c,
                    "k": 2,
                    "pruning": pruning,
                    "k_min_size": len(km),
                    "candidate_bound": cand_bound,
                    "admissible_worlds": res.world_count,  # type: ignore[attr-defined]
                    "k_min_ms": round(t_kmin, 3),
                    "sat_full_ms": round(t_sat_full, 3),
                    "sat_target_ms": round(t_sat_one, 3),
                }
            )

    # Pass-budget anytime precision curve on 8 independent/coupled diamonds (c=8, k=2)
    fw_b = make_reconvergent_diamonds(8, k=2, upstream_pruning=False)
    exact_b = evaluate_conditioned(fw_b)
    decidable_targets = [f"y{i}" for i in range(8)]
    assert all(exact_b.labels[y] is OUT for y in decidable_targets)
    budget_curve: list[dict[str, object]] = []
    for limit in (0, 2, 4, 8, 16, 32, 64, 128, 256):
        t_ms, capped = _time_ms(evaluate_conditioned, fw_b, max_worlds=limit)
        recovered = sum(capped.labels[y] is OUT for y in decidable_targets)  # type: ignore[attr-defined]
        budget_curve.append(
            {
                "max_worlds": limit,
                "used_hubs": len(capped.conditioning_set),  # type: ignore[attr-defined]
                "worlds": capped.world_count,  # type: ignore[attr-defined]
                "targets_decided": recovered,
                "targets_total": len(decidable_targets),
                "ms": round(t_ms, 3),
            }
        )
    return {"scaling": scaling, "budget_curve": budget_curve}


def bench_head_to_head(seed: int, count: int = 80) -> dict[str, object]:
    """Compare all 6 baselines on seeded mixed Boolean reconvergent frameworks."""
    rng = random.Random(seed)
    t_per_hub: list[float] = []
    t_kmin: list[float] = []
    t_kfork: list[float] = []
    t_oracle: list[float] = []
    t_sat_full: list[float] = []
    t_sat_one: list[float] = []
    t_clique: list[float] = []
    clique_count = 0
    lost_labels = 0
    decidable_labels = 0
    kmin_worlds: list[int] = []
    kfork_worlds: list[int] = []
    oracle_resolutions: list[int] = []

    for _ in range(count):
        fw = make_mixed_reconvergent_sample(rng, n_hubs=3)
        ms_base, base = _time_ms(evaluate, fw)
        kf = compute_fork_set(fw, base)  # type: ignore[arg-type]
        km = compute_min_conditioning_set(fw, base)  # type: ignore[arg-type]
        ms_km, r_km = _time_ms(evaluate_conditioned, fw, km)
        ms_kf, r_kf = _time_ms(evaluate_conditioned, fw, kf)
        ms_or, r_or = _time_ms(evaluate_oracle, fw)
        ms_sf, r_sf = _time_ms(evaluate_sat, fw)
        ms_so, _ = _time_ms(evaluate_sat, fw, target="y")

        assert r_km.labels == r_kf.labels == r_or.labels == r_sf  # type: ignore[attr-defined]
        t_per_hub.append(ms_base)
        t_kmin.append(ms_km)
        t_kfork.append(ms_kf)
        t_oracle.append(ms_or)
        t_sat_full.append(ms_sf)
        t_sat_one.append(ms_so)
        kmin_worlds.append(r_km.world_count)  # type: ignore[attr-defined]
        kfork_worlds.append(r_kf.world_count)  # type: ignore[attr-defined]
        oracle_resolutions.append(r_or.resolution_count)  # type: ignore[attr-defined]

        for a, lbl in r_km.labels.items():  # type: ignore[attr-defined]
            if lbl is not UNDEC:
                decidable_labels += 1
                if base.labels[a] is UNDEC:  # type: ignore[attr-defined]
                    lost_labels += 1

        # Whole-graph preferred solver on first 20 instances (exponential in gadget size)
        if clique_count < 20:
            encoded = clique_encode_boolean(fw)
            ms_cl, cl_labels = _time_ms(sceptical_preferred, encoded)
            assert cl_labels["y"] == r_km.labels["y"]  # type: ignore[index,attr-defined]
            t_clique.append(ms_cl)
            clique_count += 1

    def _stats(xs: list[float]) -> dict[str, float]:
        return {
            "median_ms": round(statistics.median(xs), 3),
            "mean_ms": round(statistics.mean(xs), 3),
            "max_ms": round(max(xs), 3),
        }

    return {
        "count": count,
        "clique_subset_count": clique_count,
        "per_hub": _stats(t_per_hub),
        "per_hub_lost_decidable_pct": round(100.0 * lost_labels / max(1, decidable_labels), 2),
        "k_min": {**_stats(t_kmin), "mean_worlds": round(statistics.mean(kmin_worlds), 2)},
        "k_fork": {**_stats(t_kfork), "mean_worlds": round(statistics.mean(kfork_worlds), 2)},
        "oracle": {**_stats(t_oracle), "mean_resolutions": round(statistics.mean(oracle_resolutions), 2)},
        "sat_full": _stats(t_sat_full),
        "sat_target": _stats(t_sat_one),
        "clique_preferred": _stats(t_clique),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Run DeCAF benchmarks.")
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--output", type=Path, default=None)
    args = parser.parse_args()

    results = {
        "seed": args.seed,
        "python_version": sys.version.split()[0],
        "corpus_profile": profile_theorem2_corpus(),
        "head_to_head": bench_head_to_head(args.seed, count=80),
        "serial_fork_feeders": bench_serial_fork_feeders(),
        "read_once_ktt": bench_read_once_ktt(),
        "diamonds": bench_diamonds_and_budget(),
    }
    payload = json.dumps(results, indent=2)
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(payload + "\n", encoding="utf-8")
    print(payload)


if __name__ == "__main__":
    main()
