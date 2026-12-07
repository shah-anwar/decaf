# DeCAF Lean 4 mechanisation

Pure Lean 4 (v4.36.0, standard library only) proofs of conditioned soundness and exactness, read-once and fork-set exactness, the unique minimum conditioning set and its exactness, and the sceptical preferred agreement conjecture in Remark 2. The library entry point is `import Decaf`.

## Build and audit

Run these commands from the `lean/` directory.

```powershell
lake build
lake env lean Decaf/MainTheorems.lean
lake env leanchecker Decaf.MainTheorems
rg -n '\b(sorry|admit|native_decide|sorryAx|axiom)\b' Decaf Decaf.lean
```

The audit search returned no matches, and `leanchecker` exited successfully. The output below is from `lake build` after `lake clean`.

```text
✔ [2/28] Built Decaf.Label (626ms)
✔ [4/28] Built Decaf.Dung (1.5s)
✔ [6/28] Built Decaf.Templates (1.6s)
✔ [8/28] Built Decaf.Tree (1.2s)
✔ [10/28] Built Decaf.Syntax (1.1s)
✔ [12/28] Built Decaf.Semantics (1.0s)
✔ [14/28] Built Decaf.Soundness (1.3s)
✔ [16/28] Built Decaf.Conditioning (1.1s)
✔ [18/28] Built Decaf.Exactness (2.3s)
✔ [20/28] Built Decaf.Examples (2.4s)
✔ [22/28] Built Decaf.CliqueEquivalence (2.5s)
ℹ [24/28] Built Decaf.MainTheorems (854ms)
info: Decaf/MainTheorems.lean:4:0: 'Decaf.theorem2_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:5:0: 'Decaf.theorem2_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:6:0: 'Decaf.read_once_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:7:0: 'Decaf.forkSet_is_conditioning_set' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:8:0: 'Decaf.fork_set_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:9:0: 'Decaf.minConditioningSet_is_conditioning_set' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:10:0: 'Decaf.minConditioningSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:11:0: 'Decaf.theorem3_clique_preferred_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:12:0: 'Decaf.display_exact_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:13:0: 'Decaf.theorem3_conditioned_all_arguments' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:14:0: 'Decaf.theorem3_minConditioningSet_all_arguments' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:15:0: 'Decaf.admissibleWorld_realizable' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Decaf/MainTheorems.lean:16:0: 'Decaf.conditioning_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [26/28] Built Decaf (881ms)
Build completed successfully (28 jobs).
```

## Paper-to-Lean map

| Paper | Lean declaration | Module |
| --- | --- | --- |
| Definitions 3 and 4 | `Framework`, `WellFormed`, `Framework.outgoing` | [Syntax.lean](Decaf/Syntax.lean) |
| Table 1 | `HubTemplate`, `DependencyGate`, `Hub.choices` | [Templates.lean](Decaf/Templates.lean) |
| Definition 6 | `cliqueEncode`, including the Boolean reliance and gate gadgets | [CliqueEquivalence.lean](Decaf/CliqueEquivalence.lean) |
| Definitions 7–9 | `perHubLabel`, `JointChoiceResolution`, `resLabel`, `admissibleWorld`, `conditionedLabel` | [Semantics.lean](Decaf/Semantics.lean) |
| Definition 10 | `Path`, `IsConditioningSet`, `IsReadOnce`, `forkSet` | [Conditioning.lean](Decaf/Conditioning.lean) |
| Appendix A.1 | `lemma_A1_shape` | [Syntax.lean](Decaf/Syntax.lean) |
| Appendix A.2 | `lemma_A2_trees` | [Tree.lean](Decaf/Tree.lean) |
| Appendix A.3 | `lemma_A3_hubs_and_templates` | [Templates.lean](Decaf/Templates.lean) |
| Appendix A.4 | `lemma_A4_soundness`, `lemma_A4_partial_soundness`, `lemma_A4_partial_deterministic` | [Soundness.lean](Decaf/Soundness.lean) and [Exactness.lean](Decaf/Exactness.lean) |
| Appendix A.5 | `lemma_A5_independence` | [Conditioning.lean](Decaf/Conditioning.lean) |
| Appendix A.6 | `combine_disjoint`, `lemma_A6_local_achievability` | [Exactness.lean](Decaf/Exactness.lean) |
| Appendix A.7 | `lemma_A7_separation` | [Conditioning.lean](Decaf/Conditioning.lean) |
| Appendix A.8 | `lemma_A8_feasibility` | [Exactness.lean](Decaf/Exactness.lean) |
| Appendix A.9 | `Framework.completion`, `lemma_A9_extension` | [Exactness.lean](Decaf/Exactness.lean) |
| Corollary A.1 (World Feasibility) | `admissibleWorld_realizable` | [Exactness.lean](Decaf/Exactness.lean) |
| Precision Monotonicity (anytime refinement) | `conditioning_monotone` | [Exactness.lean](Decaf/Exactness.lean) |
| Theorem 2(1) | `theorem2_sound` | [Soundness.lean](Decaf/Soundness.lean) |
| Theorem 2(2) | `theorem2_exact`, `read_once_exact`, `fork_set_exact` | [Exactness.lean](Decaf/Exactness.lean) |
| Fork set validity | `forkSet_is_conditioning_set` | [Conditioning.lean](Decaf/Conditioning.lean) |
| Remark 2 / Theorem 3 & Corollary 2 | `theorem3_clique_preferred_equivalence`, `theorem3_option`, `theorem3_nonoption`, `theorem3_three_valued`, `display_exact_selection`, `theorem3_conditioned_all_arguments`, `theorem3_minConditioningSet_all_arguments` | [CliqueEquivalence.lean](Decaf/CliqueEquivalence.lean) |
| Figure 3 & witnesses | `fig3_wellFormed`, `fig3_H3_conditioning`, `fig3_H4_not_conditioning`, `fig3_conditioned_y_out`, `serialFork_strict_subset`, `rivalDepGate_wellFormed` | [Examples.lean](Decaf/Examples.lean) |

`UnattackedExhaustiveness` requires that each explicit exhaustiveness root be free of original attackers and flattened incoming feed attackers. An emitter reliance into exhaustiveness contributes an attacker through its helper. This is the unattacked condition used by the paper's executable clique probe. The proof covers mutual rebuts attached to hub options. It preserves an observed reply-tree label by selecting its internally accepted root when needed, then completes the later choices. The two preferred unanimity tests are equivalent to the resolution tests, with `theorem3_three_valued` giving equality of the resulting labels.

`scc_recursive_preferred` uses a topological partition into irreflexive symmetric layers. The layer restriction is essential for the residual obtained solely by removing targets of earlier accepted arguments. `residual_without_layer_symmetry_counterexample` verifies the directed-triangle example with an outgoing attack on a later singleton.

The macro-graph indexes each incoming occurrence and generates each outgoing list with the same multiplicities. `grounded_complete` and `grounded_least` identify the inductive grounded derivations with the least informative complete labelling. Weighted templates use natural weights and thresholds after clearing a common denominator. Definitions involving arbitrary sets and unanimity tests use classical decidability.

## Unique minimum conditioning set

`minConditioningSet` includes hubs with distinct first wires that reconverge in the reduced multigraph. It also includes a hub when one wire leads to an already forced hub and another wire survives the reduction. Paths track wire occurrences, including parallel feeds.

`minConditioningSet_is_conditioning_set` proves validity and `minConditioningSet_subset` proves inclusion in every conditioning set. Together they establish the unique least conditioning set and hence the unique minimum by cardinality. `minConditioningSet_subset_forkSet` compares it with the fork set, and `minConditioningSet_exact` gives conditioned exactness.

In the well-formed Figure 3 variant `serialFork`, both feeds into the discharge tree come from `H_4`. Its parallel wires force `H_4` into the minimum set. `H_3` reaches discharge by both paths through its sole outgoing wire, so it belongs to `forkSet` and lies outside the minimum. `serialFork_strict_subset` checks strict inclusion.

## Module sizes

Counts include comments and blank lines. The Lean sources contain 6710 lines.

| File | Lines | Content |
| --- | ---: | --- |
| [Decaf.lean](Decaf.lean) | 1 | Library entry point |
| [Label.lean](Decaf/Label.lean) | 139 | Three-valued labels, concretisation and refinement |
| [Templates.lean](Decaf/Templates.lean) | 425 | Table 1, hub choices and weighted dependency templates |
| [Tree.lean](Decaf/Tree.lean) | 548 | Grounded and strictly resolved extended reply trees |
| [Syntax.lean](Decaf/Syntax.lean) | 182 | Typed hubs, extended trees and the topological multigraph |
| [Semantics.lean](Decaf/Semantics.lean) | 175 | Per-hub evaluation, joint choice resolutions and conditioned runs |
| [Soundness.lean](Decaf/Soundness.lean) | 305 | Theorem 2(1), run refinement, and subset refinement (`run_refines_subset`) |
| [Conditioning.lean](Decaf/Conditioning.lean) | 462 | Multiplicity-sensitive paths, independence, separation, fork sets and the minimum conditioning set |
| [Exactness.lean](Decaf/Exactness.lean) | 1391 | Local realizability, feasibility, extension, world-feasibility corollary, precision monotonicity (`conditioning_monotone`), and Theorem 2(2) |
| [Dung.lean](Decaf/Dung.lean) | 365 | Admissibility, preferred extensions, stability and SCC decomposition |
| [CliqueEquivalence.lean](Decaf/CliqueEquivalence.lean) | 2167 | Pure-Dung encoding, three-valued equivalence, and exact sceptical selection for all arguments |
| [Examples.lean](Decaf/Examples.lean) | 533 | Figure 3, strict fork-set inclusion witness, and rival-hub dependency gate witness |
| [MainTheorems.lean](Decaf/MainTheorems.lean) | 17 | Public imports and axiom audit |

## Checked statements

```lean
Decaf.theorem2_sound {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F) (K : F.HubSet)
  (σ : F.JointChoiceResolution) (u : F.Argument) : Decaf.Label.inGamma (F.resLabel σ u) (F.conditionedLabel K u)
Decaf.theorem2_exact {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F) {K : F.HubSet}
  (hK : Decaf.IsConditioningSet F K) (u : F.Argument) (b : Bool) :
  Decaf.Label.inGamma b (F.conditionedLabel K u) ↔ ∃ σ, F.resLabel σ u = b
Decaf.conditioning_monotone {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F)
  {K₁ K₂ : F.HubSet} (hsub : ∀ v, K₁ v → K₂ v) (u : F.Argument) :
  Decaf.Label.refines (F.conditionedLabel K₂ u) (F.conditionedLabel K₁ u)
Decaf.read_once_exact {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F) (hro : Decaf.IsReadOnce F)
  (u : F.Argument) (b : Bool) : Decaf.Label.inGamma b (F.perHubLabel u) ↔ ∃ σ, F.resLabel σ u = b
Decaf.forkSet_is_conditioning_set {n : Nat} (F : Decaf.Framework n) : Decaf.IsConditioningSet F (Decaf.forkSet F)
Decaf.fork_set_exact {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F) (u : F.Argument) (b : Bool) :
  Decaf.Label.inGamma b (F.conditionedLabel (Decaf.forkSet F) u) ↔ ∃ σ, F.resLabel σ u = b
Decaf.minConditioningSet {n : Nat} (F : Decaf.Framework n) : F.HubSet
Decaf.minConditioningSet_is_conditioning_set {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F) :
  Decaf.IsConditioningSet F (Decaf.minConditioningSet F)
Decaf.minConditioningSet_subset {n : Nat} {F : Decaf.Framework n} {K : F.HubSet} (hK : Decaf.IsConditioningSet F K)
  (u : F.Vertex) : Decaf.minConditioningSet F u → K u
Decaf.minConditioningSet_subset_forkSet {n : Nat} {F : Decaf.Framework n} (u : F.Vertex) :
  Decaf.minConditioningSet F u → Decaf.forkSet F u
Decaf.minConditioningSet_exact {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F) (u : F.Argument) (b : Bool) :
  Decaf.Label.inGamma b (F.conditionedLabel (Decaf.minConditioningSet F) u) ↔ ∃ σ, F.resLabel σ u = b
Decaf.Examples.serialFork_wellFormed : Decaf.WellFormed Decaf.Examples.serialFork
Decaf.Examples.serialFork_strict_subset :
  (∀ (u : Decaf.Examples.serialFork.Vertex),
      Decaf.minConditioningSet Decaf.Examples.serialFork u → Decaf.forkSet Decaf.Examples.serialFork u) ∧
    ∃ u, Decaf.forkSet Decaf.Examples.serialFork u ∧ ¬Decaf.minConditioningSet Decaf.Examples.serialFork u
Decaf.theorem3_clique_preferred_equivalence {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F)
  (hE : Decaf.Clique.UnattackedExhaustiveness F) (hB : Decaf.Clique.BooleanGates F) (u : F.Argument) :
  ((Decaf.cliqueEncode F).sceptPrefIn (Decaf.Clique.original F u) ↔
      ∀ (σ : F.JointChoiceResolution), Decaf.Clique.ResolutionIn F σ u) ∧
    ((Decaf.cliqueEncode F).sceptPrefOut (Decaf.Clique.original F u) ↔
      ∀ (σ : F.JointChoiceResolution), ¬Decaf.Clique.ResolutionIn F σ u)
Decaf.theorem3_three_valued {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F)
  (hE : Decaf.Clique.UnattackedExhaustiveness F) (hB : Decaf.Clique.BooleanGates F) (u : F.Argument) :
  Decaf.scepticalLabel ((Decaf.cliqueEncode F).sceptPrefIn (Decaf.Clique.original F u))
      ((Decaf.cliqueEncode F).sceptPrefOut (Decaf.Clique.original F u)) =
    Decaf.scepticalLabel (∀ (σ : F.JointChoiceResolution), Decaf.Clique.ResolutionIn F σ u)
      (∀ (σ : F.JointChoiceResolution), ¬Decaf.Clique.ResolutionIn F σ u)
Decaf.theorem3_nonoption {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F)
  (hE : Decaf.Clique.UnattackedExhaustiveness F) (hB : Decaf.Clique.BooleanGates F) (u : F.Argument)
  (hu : ¬Decaf.Clique.IsOption F u.vertex ↑u.index) :
  ((Decaf.cliqueEncode F).sceptPrefIn (Decaf.Clique.original F u) ↔
      ∀ (σ : F.JointChoiceResolution), F.resLabel σ u = true) ∧
    ((Decaf.cliqueEncode F).sceptPrefOut (Decaf.Clique.original F u) ↔
      ∀ (σ : F.JointChoiceResolution), F.resLabel σ u = false)
Decaf.theorem3_option {n : Nat} {F : Decaf.Framework n} (hF : Decaf.WellFormed F)
  (hE : Decaf.Clique.UnattackedExhaustiveness F) (hB : Decaf.Clique.BooleanGates F) (u : F.Argument) {h : Fin n}
  {x : Fin (F.arity h)} (hr : ↑u.index = 0) (hx : Decaf.Clique.OptionOf F u.vertex h x) :
  ((Decaf.cliqueEncode F).sceptPrefIn (Decaf.Clique.original F u) ↔
      ∀ (σ : F.JointChoiceResolution), σ.choice h = some x) ∧
    ((Decaf.cliqueEncode F).sceptPrefOut (Decaf.Clique.original F u) ↔
      ∀ (σ : F.JointChoiceResolution), σ.choice h ≠ some x)
Decaf.Examples.fig3_wellFormed : Decaf.WellFormed Decaf.Examples.fig3
Decaf.Examples.fig3_H3_conditioning : Decaf.IsConditioningSet Decaf.Examples.fig3 Decaf.Examples.onlyH3
Decaf.Examples.fig3_H4_not_conditioning : ¬Decaf.IsConditioningSet Decaf.Examples.fig3 Decaf.Examples.onlyH4
Decaf.Examples.fig3_conditioned_y_out :
  Decaf.Examples.fig3.conditionedLabel Decaf.Examples.onlyH3 Decaf.Examples.y = Decaf.Label.out
```
