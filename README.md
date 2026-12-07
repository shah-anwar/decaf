# DeCAF: Dependency–Choice Argumentation Frameworks

Pure-Python reference engine, differential verification suite, comparative solver benchmarks, and pure Lean 4 mechanisation for **DeCAF: Dependency–Choice Argumentation Frameworks**.

## Overview

DeCAF extends append-only, scheme-governed, rooted **reply forests** to handle four deliberation patterns while preserving tractable semantics:

1. **Shared dependencies** with coupled reinstatement and local *"not here"* exceptions (`1-Hubs` and 1-to-many reliance emitters).
2. **Rival observations** with consequences of their own (append-only `Rival` move into a dependency hub, preserving all emitter reliances and dependency gates referencing that hub).
3. **$k$-way mutually exclusive choices** ($k \ge 3$) with $O(k)$ membership links instead of an $O(k^2)$ clique.
4. **Sceptical reasoning by cases** (floating conclusions) over surviving alternatives, guarded by a unique, challengeable exhaustiveness argument $\varepsilon_H$.

The companion codebase implements and verifies the paper's core results:

- **Soundness and exactness of forward split-point cutset conditioning** (Theorem 2): bottom-up evaluation is sound for any conditioning set $K$ (enabling an anytime pass-budget fallback), polynomial and exact on the read-once fragment ($K = \varnothing$), and exact in $\mathrm{FPT}(k+c)$ time whenever $K$ satisfies the forward split-point criterion.
- **Unique least structural conditioning set $K_{\min}$** (Corollary 1): every well-formed DeCAF has a unique least structural conditioning set $K_{\min} \subseteq K_{\mathrm{fork}}$, computable in $O(|\mathcal{H}|\cdot N)$ time via `compute_min_conditioning_set` and used by default in `evaluate_conditioned`.
- **Clique–preferred equivalence and exact sceptical selection** (Theorem 3, Corollary 2): for every well-formed DeCAF with unattacked exhaustiveness arguments and Boolean dependency gates ($\Delta_g \subseteq \mathcal{H}_{\mathrm{dep}}$), full three-valued sceptical acceptance over joint choice resolutions (with hub options read by selection) coincides pointwise with sceptical preferred acceptance of its pure-Dung clique encoding; applying the $\mathrm{Ex}(H)$-guarded display rule to $\mathcal{L}_{K_{\min}}$ recovers exact sceptical selection on every hub option, extending exact polynomial / $\mathrm{FPT}(k+c)$ decision to every original argument $u \in A$.
- **Well-founded deterministic explanations** (Proposition 4): grounded justification ranks inside each expanded extended reply tree eliminate circular explanations across mutual rebuts, distinguish exact conditioned runs from sound approximate partial-conditioning runs, and report all six causes of `UNDEC` labels.
- **3-Tier SCC-aware incremental evaluation** (Proposition 5): `IncrementalEvaluator` lifts reply forests' SCC-condensation single-path grounded propagation into a three-tier online engine (Tier 1 intra-tree SCC walk with $O(1)$ ordinary-reply admission; Tier 2 topological dirty-queue propagation over $\operatorname{Mac}(\mathcal{F})$; Tier 3 selective $K_{\min}$ refresh and sink-tree local cached-world sweeps), benchmarked against persistent activation-literal incremental CDCL SAT (`Cadical195`).

## Repository layout

| Path | Contents |
|---|---|
| [`src/decaf/`](src/decaf/) | Pure-Python reference engine (Python $\ge 3.11$, standard library only at runtime, strict `mypy` and `ruff`), including stateless `evaluate_conditioned` and stateful 3-tier `IncrementalEvaluator`. |
| [`tests/`](tests/) | Paper examples (Figs. 1–4), directional reply-forest / move / explanation / exact-selection / Proposition 3(2) path-decomposition / `IncrementalEvaluator` differential regression tests, differential fuzzing against brute-force oracles, and executable clique-encoding probes. |
| [`benchmarks/`](benchmarks/run_benchmarks.py) | Reproducible corpus-profile, structured scaling, 8 stylised clinical guideline scenarios ([`clinical_scenarios.py`](benchmarks/clinical_scenarios.py)), static comparative runtime benchmarks, and online `IncrementalEvaluator` vs. persistent activation-literal `IncrementalDeCAFSAT` (`Cadical195`) benchmarks. |
| [`lean/`](lean/README.md) | Pure Lean 4 (`v4.36.0`, standard library only, zero Mathlib; 6,710 lines across 13 modules) mechanisation of Theorem 2, precision monotonicity (`conditioning_monotone`), $K_{\min}$, Corollary A.1 (`admissibleWorld_realizable`), Theorem 3, Corollary 2 (`display_exact_selection`), and non-vacuity witnesses (`fig3`, `serialFork`, `rivalDepGate`). |

## Python reference engine

Install in editable mode with development tools from the repository root:

```bash
python -m pip install -e ".[dev]"
```

Quick example:

```python
from decaf import (
    DeCAF,
    add_dependency,
    add_reply,
    annotate_gate,
    compute_min_conditioning_set,
    evaluate,
    evaluate_conditioned,
    explain,
    render_text,
)

framework = add_dependency(DeCAF(), "lab", "result", "fact_claim")
framework = add_reply(framework, "order", reliances=("lab",))
framework = add_reply(framework, "wrong patient", "result")
result = evaluate(framework)
assert result.labels["order"] == "OUT"
print(render_text(explain(framework, result, "order")))
```

Key evaluation and history APIs:

- `evaluate(framework)` runs the single-pass per-hub evaluator (exact on read-once frameworks; sound in general).
- `evaluate_conditioned(framework, conditioning_set=..., max_worlds=..., trace=...)` runs forward split-point cutset conditioning, **defaulting to $K_{\min}$** (`compute_min_conditioning_set`; `compute_fork_set` is also exported). `budget_undec` flags undecided arguments in omitted cones that may become decided under additional conditioning.
- `IncrementalEvaluator(framework=..., max_worlds=...)` maintains exact conditioned labels online across append-only moves (`add_reply`, `add_dependency`, `add_rival`, `add_option`, `add_gate`, `annotate_gate`, `apply_move`), returning an `IncrementalUpdate` with changed labels and per-tier telemetry (`clusters_visited`, `macro_vertices_visited`, `k_min_recomputed`, `components_reswept`, `worlds_evaluated`).
- `result.labels` holds internal labels; `result.display_labels` holds hub-committed labels guarded by $\mathrm{Ex}(H)$ (sound in general, and exact for sceptical selection under any conditioning set such as $K_{\min}$). For weighted threshold gates, float inputs use their decimal spelling in the sum.
- Dependency gates (`DEP_ALL`, `DEP_ANY`, `DEP_NONE`, `AT_LEAST`, `WSUM`) reference stable dependency-hub IDs ($\Delta_g \subseteq \mathcal{H}_{\mathrm{dep}}$), so 1-Hubs grow into rival hubs without rewiring.
- `MoveEvent`, `apply_move`, `annotate_gate`, `to_dict`, `MoveEvent.from_dict`, and `replay(events, prefix=n)` support append-only serialisation and prefix replay.

### Running Python verification & benchmarks

```bash
pytest -s
pytest -m slow -s
mypy src
ruff check src tests benchmarks
```

For the comparative SAT and scaling benchmarks (install optional `python-sat`):

```bash
python -m pip install -e ".[dev,bench]"
python benchmarks/run_benchmarks.py --seed 2026 --reps 5
```

## Lean 4 mechanisation

The `lean/` directory contains a self-contained Lean 4 (`v4.36.0`, standard library only) formalisation with zero `sorry`, `admit`, `native_decide`, or custom axioms. Build and kernel-check from `lean/`:

```bash
cd lean
lake build
lake env lean Decaf/MainTheorems.lean
lake env leanchecker Decaf.MainTheorems
```

Checked main theorems (all 13 depending only on standard axioms `[propext, Classical.choice, Quot.sound]`):

- `Decaf.theorem2_sound`, `Decaf.theorem2_exact`, `Decaf.read_once_exact`
- `Decaf.conditioning_monotone` (precision monotonicity / anytime refinement under $K_1 \subseteq K_2$)
- `Decaf.forkSet_is_conditioning_set`, `Decaf.fork_set_exact`
- `Decaf.minConditioningSet_is_conditioning_set`, `Decaf.minConditioningSet_subset`, `Decaf.minConditioningSet_exact`
- `Decaf.admissibleWorld_realizable` (Corollary A.1: full-conditioning world feasibility)
- `Decaf.theorem3_clique_preferred_equivalence` (plus `theorem3_three_valued`, `theorem3_option`, `theorem3_nonoption`)
- `Decaf.display_exact_selection`, `Decaf.theorem3_conditioned_all_arguments`, `Decaf.theorem3_minConditioningSet_all_arguments`

See [`lean/README.md`](lean/README.md) for the full paper-to-Lean map, module inventory, and exact theorem signatures.

## License

MIT — see [`LICENSE`](LICENSE).
