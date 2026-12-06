# DeCAF: Dependency–Choice Argumentation Frameworks

Pure-Python reference engine, differential verification suite, and pure Lean 4 mechanisation for **DeCAF: Dependency–Choice Argumentation Frameworks**.

## Overview

DeCAF extends append-only, scheme-governed tree-like argumentation frameworks (*reply forests*) to support four deliberation patterns while preserving tractable semantics:

1. **Shared dependencies** with coupled reinstatement and local *"not here"* exceptions (`1-Hubs` and 1-to-many reliance emitters).
2. **Rival observations** with consequences of their own (append-only `Rival` move into a dependency hub, no rewiring).
3. **$k$-way mutually exclusive choices** ($k \ge 3$) with $O(k)$ membership links instead of an $O(k^2)$ clique.
4. **Sceptical reasoning by cases** (floating conclusions) over surviving alternatives, guarded by an explicit, challengeable exhaustiveness argument $\varepsilon_H$.

The companion codebase implements and verifies the paper's core results:

- **Soundness and exactness of forward split-point cutset conditioning** (Theorem 2): bottom-up evaluation is sound for any conditioning set $K$ (enabling an anytime pass-budget fallback), polynomial and exact on the read-once fragment ($K = \varnothing$), and exact whenever $K$ satisfies the split-point conditions.
- **Unique minimum conditioning set $K_{\min}$**: every well-formed DeCAF has a unique least conditioning set $K_{\min} \subseteq K_{\mathrm{fork}}$, computable in polynomial time via `compute_min_conditioning_set`.
- **Clique–preferred equivalence** (Theorem 3): for every well-formed DeCAF with unattacked exhaustiveness arguments and Boolean gates, full three-valued sceptical acceptance over joint choice resolutions (with hub options read by selection) coincides with sceptical preferred acceptance of its pure-Dung clique encoding.

## Repository layout

| Path | Contents |
|---|---|
| [`src/decaf/`](src/decaf/) | Pure-Python reference engine (Python $\ge 3.11$, standard library only at runtime, strict `mypy` and `ruff`). |
| [`tests/`](tests/) | Paper examples (Figs. 1–4), invariant/move tests, differential fuzzing against the brute-force resolution oracle, and executable clique-encoding probes. |
| [`lean/`](lean/README.md) | Pure Lean 4 (`v4.36.0`, standard library only, zero Mathlib) mechanisation of Theorem 2, $K_{\min}$, Theorem 3, and the Figure 3 / strict-inclusion witnesses. |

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
- `evaluate_conditioned(framework, conditioning_set=..., max_worlds=..., trace=...)` runs forward split-point cutset conditioning, defaulting to `K_fork` (`compute_min_conditioning_set(framework)` computes the unique minimum conditioning set $K_{\min}$). `budget_undec` flags undecided arguments in omitted cones that may gain precision with a larger pass budget.
- `result.labels` holds internal labels; `result.display_labels` holds hub-committed labels. For weighted threshold gates, float inputs use their decimal spelling in the sum.
- `MoveEvent`, `apply_move`, `to_dict`, `MoveEvent.from_dict`, and `replay(events, prefix=n)` support append-only serialisation and prefix replay.

### Running Python verification

```bash
pytest
pytest -m slow
mypy src
ruff check src tests
```

Pass `-s` to `pytest` to print differential sweep counts (1,600 Theorem 1 graphs / 14,852 resolutions; 5,700 Theorem 2 graphs / 691,736 resolutions, with $K_{\min}$ verified against 14,684 valid conditioning sets and strictly smaller than $K_{\mathrm{fork}}$ on 27 graphs; and 4,550 clique-encoding probe graphs / 117,306 resolutions — all with zero discrepancies).

## Lean 4 mechanisation

The `lean/` directory contains a self-contained Lean 4 (`v4.36.0`, standard library only) formalisation with zero `sorry`, `admit`, `native_decide`, or custom axioms. Build and kernel-check from `lean/`:

```bash
cd lean
lake build
lake env lean Decaf/MainTheorems.lean
lake env leanchecker Decaf.MainTheorems
```

Checked main theorems (all depending only on standard axioms `[propext, Classical.choice, Quot.sound]`):

- `Decaf.theorem2_sound`, `Decaf.theorem2_exact`, `Decaf.read_once_exact`
- `Decaf.forkSet_is_conditioning_set`, `Decaf.fork_set_exact`
- `Decaf.minConditioningSet_is_conditioning_set`, `Decaf.minConditioningSet_subset`, `Decaf.minConditioningSet_exact`
- `Decaf.theorem3_clique_preferred_equivalence` (plus `theorem3_three_valued`, `theorem3_option`, `theorem3_nonoption`)

See [`lean/README.md`](lean/README.md) for the full paper-to-Lean map, module inventory, and exact theorem signatures.

## License

MIT — see [`LICENSE`](LICENSE).
