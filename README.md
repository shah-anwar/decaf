# DeCAF `v0.7.0`: Dependency–Choice Argumentation Frameworks

Pure-Python reference engine (Layer 1 Core + Layer 2 Builder), differential verification suite, comparative solver benchmarks, and pure Lean 4 mechanisation for **DeCAF `v0.7.0`** (`Inquiries | Records | Reply Forest`).

> **Historical archive:** `v0.6.0` specs & research notes are preserved verbatim in [`docs/archive/v0.6.0/`](docs/archive/v0.6.0/) and [`research/archive/v0.6.0/`](research/archive/v0.6.0/).

## Overview

DeCAF `v0.7.0` cleanly separates **Layer 1 (Core Formal Theory)** from **Layer 2 (Application & Agent Builder Ergonomics)**:

- **Layer 1 — Core DeCAF Theory** (`types.py`, `validation.py`, `templates.py`, `evaluate.py`, `oracle.py`, `flatten.py`, `incremental.py`, `explain.py`, and `lean/`):
  1. **`Records` with immutable-rank Entries, `MISSING` markers, attackable Supersede Bars, and Inquiry mutual-rebut locks (`q <---> pending(q)`):** supports top/middle/bottom append-only in-place backfill, exact 1-sentence `Active` suppression (`rank(x) < rank(s) < rank(y)`) with automatic dormant-and-revive and bar-attack peer merging, and `History(require_complete)` with `MISSING` isolation.
  2. **Strict gate isolation:** `RecordGate` reads 1 `Record` via a pure 3-valued classifier `φ: Entry → Label`; `CompositeGate` combines `RecordGate`/`CompositeGate` booleans (`ALL | ANY | NONE | AT_LEAST | WSUM`); `ChoiceHub` has **no exhaustiveness argument `E`**; `HubGate` reads 1 `ChoiceHub` via strictly **`beta: option_id → bool`** (no value links, no option metadata).
  3. **3-Side Border Law:** strict left → right flow (`Inquiries | Records | Reply Forest`); only `->>` reliances cross from `Records` into `Reply Forest`; unreferenced left-side `Records` are valid and 100% deterministic.
  4. **Unconditional pure-Dung 4-cycle + clique flattening:** Supersede Bars flatten via 4-node even cycles (zero odd cycles, zero `E` caveat).
  5. **3-Tier SCC-aware `IncrementalEvaluator`:** $O(1)$ ordinary-reply admission + intra-tree SCC walk, topological macro-DAG dirty queue, and selective `K_min` refresh + sink-tree cached-world sweeps.
- **Layer 2 — Application / Agent Builder Layer** (`moves.py`, `builder.py`):
  - `(variable, subject)` Record registry (`subject = patient_ID`, `encounter_id` in `EntryMetadata`), left-side pre-population, MRN/session guardrails, `InquiryMetadata` (`target`, `author`, `timestamp`) board views, `RecordPredicate` AST & `BetaLookup`, strict blank-only `annotate_gate`, `RequirementSlot` (`g ->> d -> req(A, slot) -> A`) vs. immutable `template_refs`, and flat `$ref` atomic `apply_batch`.

## Repository Layout

| Path | Contents |
|---|---|
| [`docs/`](docs/README.md) | `v0.7.0` engineering & Lean specifications (`ENGINE_SPEC.md`, `LEAN_SPEC.md`, `REMARK_2_PROBE.md`) + `archive/v0.6.0/`. |
| [`research/`](research/README.md) | `v0.7.0` formal spec, worked examples, novelty audit, Zotero literature ledger/roster + `archive/v0.6.0/`. |
| [`src/decaf/`](src/decaf/) | Pure-Python reference engine (`>=3.11`, zero runtime deps, strict `mypy` & `ruff`) + Layer 2 `builder.py`. |
| [`tests/`](tests/) | 37 tests (33 fast + 4 heavy slow sweeps covering 3,800 seeded random frameworks with 0 discrepancies). |
| [`benchmarks/`](benchmarks/run_benchmarks.py) | 9 clinical & SRE scenario histories ([`clinical_scenarios.py`](benchmarks/clinical_scenarios.py)), growing forests ($N = 100\text{--}1{,}000$), and coupled diamonds ($c = 1\text{--}6$) vs. CaDiCaL195 SAT (0 discrepancies). |
| [`lean/`](lean/README.md) | Pure Lean 4 (`v4.36.0`, zero Mathlib; **7,161 lines across 16 modules**, **22 checked headline theorems**, zero `sorry`, `leanchecker` exit 0). |

## Quick Example

```python
from decaf import (
    ComparisonPredicate,
    DeCAF,
    RecordGate,
    RecordScope,
    RecordTemplate,
    add_entry,
    add_record,
    add_record_gate,
    add_reply,
    add_supersede,
    evaluate,
)

fw = add_record(DeCAF(), "rec_k", variable="serum_potassium", subject="pt_1")
fw = add_entry(fw, "rec_k", "e_1", value=3.8, rank=50)
fw = add_supersede(fw, "rec_k", "s_1", "e_2", value=3.1, bar_rank=75, entry_rank=100)
fw = add_supersede(fw, "rec_k", "s_2", "e_3", value=6.4, bar_rank=125, entry_rank=150)
fw = add_record_gate(
    fw,
    RecordGate("rg_k_low", "rec_k", RecordScope.ACTIVE, RecordTemplate.ALL, ComparisonPredicate("value", "<", 3.5)),
)
assert evaluate(fw).labels["rg_k_low"] == "OUT"

# Attack hemolyzed 6.4 -> s_2 goes dormant -> 3.1 wakes up automatically!
fw = add_reply(fw, "atk_hemolyzed", "e_3")
assert evaluate(fw).labels["rg_k_low"] == "IN"
```

## Running Verification & Benchmarks

```powershell
# Python verification
mypy src
ruff check src tests benchmarks
pytest -p no:cacheprovider -q
pytest -p no:cacheprovider -m slow -q

# Benchmarks (optional: pip install -e ".[dev,bench]")
python benchmarks/run_benchmarks.py --seed 2026 --reps 5 --output benchmarks/results.json

# Lean 4 kernel verification
cd lean
lake build
lake env lean Decaf/MainTheorems.lean
lake env leanchecker Decaf.MainTheorems
```

## Checked Lean 4 Headline Theorems (22 total, `[propext, Classical.choice, Quot.sound]`)

- **Theorem 2 & Cutsets:** `theorem2_sound`, `theorem2_exact`, `read_once_exact`, `conditioning_monotone`, `forkSet_is_conditioning_set`, `fork_set_exact`, `minConditioningSet_is_conditioning_set`, `minConditioningSet_subset`, `admissibleWorld_realizable`
- **`v0.7.0` Records, Supersede Bars & `MISSING`:** `RecordSpec.lemma_A3_supersede_active`, `RecordSpec.activeGateLabel_exact`, `RecordSpec.supersede_dormant_revive`, `RecordSpec.supersede_bar_attack_merges`, `RecordSpec.lemma_A3_history`, `RecordSpec.missing_ignored_when_tolerant`
- **Unconditional Theorem 3 (4-Cycle Supersede Bars + Cliques):** `SupersedeDung.supersede_dung_preferred_iff_active_choice`, `SupersedeDung.theorem3_supersede_sceptical_preferred`, `theorem3_clique_preferred_equivalence`, `display_exact_selection`, `theorem3_conditioned_all_arguments`, `theorem3_minConditioningSet_all_arguments`
- **`v0.7.0` Inquiry Refinement:** `inquiry_resolution_refines`

## License

MIT — see [`LICENSE`](LICENSE).
