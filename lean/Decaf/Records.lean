/-
  Decaf/Records.lean
  DeCAF v0.7.0 Layer 1 Records: immutable-rank Entries, MISSING markers,
  attackable Supersede Bars, Active/History exact 3-valued abstractions
  (lemma_A3_supersede_active, lemma_A3_history), dormant-and-revive,
  bar-attack peer merging, and information monotonicity.
-/

import Decaf.Templates

namespace Decaf

open Label

/-- One immutable-rank entry slot inside a Record (Layer 1). -/
structure RecordEntrySpec where
  rank : Nat
  isMissing : Bool := false
  deriving DecidableEq, Repr

/-- One attackable Supersede Bar inside a Record (Layer 1). -/
structure SupersedeBarSpec where
  rank : Nat
  deriving DecidableEq, Repr

/-- Layer 1 Record structure with k entries and m supersede bars at disjoint ranks. -/
structure RecordSpec (k m : Nat) where
  entries : Fin k → RecordEntrySpec
  bars : Fin m → SupersedeBarSpec
  disjointRanks : ∀ (i : Fin k) (b : Fin m), (entries i).rank ≠ (bars b).rank

/-- Layer 1 RecordGate templates. -/
inductive RecordTemplate where
  | all | any | none | presence | absence
  deriving DecidableEq, Repr

/-- Map RecordTemplate to HubTemplate for Active single-winner semantics. -/
def RecordTemplate.toActiveHub : RecordTemplate → HubTemplate
  | .all => .all
  | .any => .all
  | .none => .absenceV
  | .presence => .presence
  | .absence => .absence

namespace RecordSpec

variable {k m : Nat} (rec : RecordSpec k m)

/-- Non-MISSING value entries. -/
def isVal (i : Fin k) : Bool := !(rec.entries i).isMissing

/-- Exact 1-sentence 2-valued Active suppression rule:
    entry i is suppressed iff some IN bar b with rank(i) < rank(b)
    has some IN non-MISSING entry j with rank(b) < rank(j). -/
def suppressed2 (lE : Fin k → Bool) (lB : Fin m → Bool) (i : Fin k) : Prop :=
  ∃ (b : Fin m) (j : Fin k),
    rec.isVal j = true ∧
    (rec.entries i).rank < (rec.bars b).rank ∧
    (rec.bars b).rank < (rec.entries j).rank ∧
    lB b = true ∧ lE j = true

/-- An Active winner under 2-valued labels (lE, lB). -/
def activeWinner2 (lE : Fin k → Bool) (lB : Fin m → Bool) (i : Fin k) : Prop :=
  rec.isVal i = true ∧ lE i = true ∧ ¬ rec.suppressed2 lE lB i

/-- Legal 2-valued Active single-winner choice (none iff no active winner exists). -/
def ActiveChoice2 (lE : Fin k → Bool) (lB : Fin m → Bool) : Option (Fin k) → Prop
  | some i => rec.activeWinner2 lE lB i
  | none => ∀ i, ¬ rec.activeWinner2 lE lB i

/-- 3-valued definite suppression: both bar b and newer entry j are IN. -/
def defSuppressed (lE : Fin k → Label) (lB : Fin m → Label) (i : Fin k) : Prop :=
  ∃ (b : Fin m) (j : Fin k),
    rec.isVal j = true ∧
    (rec.entries i).rank < (rec.bars b).rank ∧
    (rec.bars b).rank < (rec.entries j).rank ∧
    lB b = .in_ ∧ lE j = .in_

/-- 3-valued possible suppression: both bar b and newer entry j are non-OUT. -/
def possSuppressed (lE : Fin k → Label) (lB : Fin m → Label) (i : Fin k) : Prop :=
  ∃ (b : Fin m) (j : Fin k),
    rec.isVal j = true ∧
    (rec.entries i).rank < (rec.bars b).rank ∧
    (rec.bars b).rank < (rec.entries j).rank ∧
    lB b ≠ .out ∧ lE j ≠ .out

def activeSurvivor (lE : Fin k → Label) (lB : Fin m → Label) (i : Fin k) : Prop :=
  rec.isVal i = true ∧ lE i ≠ .out ∧ ¬ rec.defSuppressed lE lB i

def activeClean (lE : Fin k → Label) (lB : Fin m → Label) (i : Fin k) : Prop :=
  rec.isVal i = true ∧ lE i = .in_ ∧ ¬ rec.possSuppressed lE lB i

/-- Exact 3-valued Active non-empty guarantee: at least one non-MISSING entry is IN. -/
def activeNonEmpty (lE : Fin k → Label) : Prop :=
  ∃ i : Fin k, rec.isVal i = true ∧ lE i = .in_

/-- Exact 3-valued Active world set W_act(R). -/
def ActiveWorld (lE : Fin k → Label) (lB : Fin m → Label) : Option (Fin k) → Prop
  | some i => rec.activeSurvivor lE lB i
  | none => ¬ rec.activeNonEmpty lE

/-- Auxiliary lemma: any nonempty subset of Fin k has an element of maximal rank. -/
private theorem exists_max_rank {P : Fin k → Prop} (hEx : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → (rec.entries j).rank ≤ (rec.entries i).rank := by
  classical
  have hAux : ∀ (L : List (Fin k)), (∃ i ∈ L, P i) →
      ∃ i ∈ L, P i ∧ ∀ j ∈ L, P j → (rec.entries j).rank ≤ (rec.entries i).rank := by
    intro L
    induction L with
    | nil =>
      rintro ⟨i, hi, _⟩
      cases hi
    | cons a rest ih =>
      rintro ⟨i, hi, hPi⟩
      by_cases ha : P a
      · by_cases hrest : ∃ x ∈ rest, P x
        · obtain ⟨m, hm, hPm, hmax⟩ := ih hrest
          by_cases hle : (rec.entries m).rank ≤ (rec.entries a).rank
          · refine ⟨a, List.mem_cons_self, ha, ?_⟩
            intro j hj hPj
            rcases List.mem_cons.mp hj with rfl | hjr
            · exact Nat.le_refl _
            · exact Nat.le_trans (hmax j hjr hPj) hle
          · refine ⟨m, List.mem_cons_of_mem _ hm, hPm, ?_⟩
            intro j hj hPj
            rcases List.mem_cons.mp hj with rfl | hjr
            · exact Nat.le_of_lt (Nat.lt_of_not_ge hle)
            · exact hmax j hjr hPj
        · refine ⟨a, List.mem_cons_self, ha, ?_⟩
          intro j hj hPj
          rcases List.mem_cons.mp hj with rfl | hjr
          · exact Nat.le_refl _
          · exact absurd ⟨j, hjr, hPj⟩ hrest
      · rcases List.mem_cons.mp hi with rfl | hir
        · exact absurd hPi ha
        · obtain ⟨m, hm, hPm, hmax⟩ := ih ⟨i, hir, hPi⟩
          refine ⟨m, List.mem_cons_of_mem _ hm, hPm, ?_⟩
          intro j hj hPj
          rcases List.mem_cons.mp hj with rfl | hjr
          · exact absurd hPj ha
          · exact hmax j hjr hPj
  obtain ⟨i, hPi⟩ := hEx
  obtain ⟨m, _, hPm, hmax⟩ := hAux (List.finRange k) ⟨i, List.mem_finRange i, hPi⟩
  exact ⟨m, hPm, fun j hPj => hmax j (List.mem_finRange j) hPj⟩

/-- Core rank theorem: whenever at least one non-MISSING entry is IN, a maximal-rank
    IN entry can never be suppressed, so an Active winner always exists! -/
theorem exists_activeWinner_of_in (lE : Fin k → Bool) (lB : Fin m → Bool)
    (hEx : ∃ i, rec.isVal i = true ∧ lE i = true) :
    ∃ i, rec.activeWinner2 lE lB i := by
  obtain ⟨m, ⟨hmv, hml⟩, hmax⟩ := rec.exists_max_rank hEx
  refine ⟨m, hmv, hml, ?_⟩
  rintro ⟨b, j, hjv, hlt1, hlt2, _, hjl⟩
  have hle := hmax j ⟨hjv, hjl⟩
  omega

/-- Every 2-valued pair (lE, lB) admits at least one legal ActiveChoice2. -/
theorem activeChoice2_nonempty (lE : Fin k → Bool) (lB : Fin m → Bool) :
    ∃ c, rec.ActiveChoice2 lE lB c := by
  classical
  by_cases h : ∃ i, rec.activeWinner2 lE lB i
  · obtain ⟨i, hi⟩ := h
    exact ⟨some i, hi⟩
  · exact ⟨none, fun i hi => h ⟨i, hi⟩⟩

/-- Key dominance theorem (used for unconditional 4-cycle Dung equivalence):
    if entry i is suppressed and w is ANY Active winner, then some IN bar separates i and w! -/
theorem activeWinner_dominates_suppressed (lE : Fin k → Bool) (lB : Fin m → Bool)
    {i w : Fin k} (hSup : rec.suppressed2 lE lB i) (hWin : rec.activeWinner2 lE lB w) :
    ∃ b : Fin m, (rec.entries i).rank < (rec.bars b).rank ∧
      (rec.bars b).rank < (rec.entries w).rank ∧ lB b = true := by
  obtain ⟨b, j, hjv, hib, hbj, hlb, hlj⟩ := hSup
  refine ⟨b, hib, ?_, hlb⟩
  have hne : (rec.entries w).rank ≠ (rec.bars b).rank := rec.disjointRanks w b
  by_cases hlt : (rec.entries w).rank < (rec.bars b).rank
  · exact absurd ⟨b, j, hjv, hlt, hbj, hlb, hlj⟩ hWin.2.2
  · omega

/-- Dormant-and-revive theorem: if every non-MISSING entry above bar b is OUT,
    bar b cannot suppress any entry i. -/
theorem supersede_dormant_revive (lE : Fin k → Bool) (lB : Fin m → Bool) (b : Fin m)
    (hDormant : ∀ j : Fin k, rec.isVal j = true → (rec.bars b).rank < (rec.entries j).rank →
      lE j = false)
    (i : Fin k) :
    rec.suppressed2 lE lB i ↔
      rec.suppressed2 lE (fun b' => if b' = b then false else lB b') i := by
  constructor
  · rintro ⟨b', j, hjv, h1, h2, hlb, hlj⟩
    by_cases heq : b' = b
    · subst heq
      have hf := hDormant j hjv h2
      exact absurd (hf.symm.trans hlj) (by decide)
    · exact ⟨b', j, hjv, h1, h2, by simpa [heq] using hlb, hlj⟩
  · rintro ⟨b', j, hjv, h1, h2, hlb, hlj⟩
    by_cases heq : b' = b
    · subst heq
      simp at hlb
    · exact ⟨b', j, hjv, h1, h2, by simpa [heq] using hlb, hlj⟩

/-- Bar-attack peer merge theorem: an OUT bar b contributes nothing to suppression. -/
theorem supersede_bar_attack_merges (lE : Fin k → Bool) (lB : Fin m → Bool) (b : Fin m)
    (hOut : lB b = false) (i : Fin k) :
    rec.suppressed2 lE lB i ↔
      ∃ b' : Fin m, b' ≠ b ∧ ∃ j : Fin k,
        rec.isVal j = true ∧ (rec.entries i).rank < (rec.bars b').rank ∧
        (rec.bars b').rank < (rec.entries j).rank ∧ lB b' = true ∧ lE j = true := by
  constructor
  · rintro ⟨b', j, hjv, h1, h2, hlb, hlj⟩
    have hne : b' ≠ b := fun h => by subst h; exact Bool.noConfusion (hOut.symm.trans hlb)
    exact ⟨b', hne, j, hjv, h1, h2, hlb, hlj⟩
  · rintro ⟨b', _, j, hjv, h1, h2, hlb, hlj⟩
    exact ⟨b', j, hjv, h1, h2, hlb, hlj⟩

/-- Soundness direction of Lemma A.3 (Active): every 2-valued ActiveChoice2 lies in ActiveWorld. -/
theorem activeChoice2_subset_world {lE : Fin k → Label} {lB : Fin m → Label}
    {lE' : Fin k → Bool} {lB' : Fin m → Bool}
    (hE : ∀ i, inGamma (lE' i) (lE i)) (hB : ∀ b, inGamma (lB' b) (lB b))
    {c : Option (Fin k)} (hc : rec.ActiveChoice2 lE' lB' c) :
    rec.ActiveWorld lE lB c := by
  cases c with
  | some i =>
    refine ⟨hc.1, (true_mem_iff _).mp (hc.2.1 ▸ hE i), ?_⟩
    rintro ⟨b, j, hjv, h1, h2, hlb, hlj⟩
    have hlb' : lB' b = true := by
      have := hB b; rw [hlb] at this; exact this
    have hlj' : lE' j = true := by
      have := hE j; rw [hlj] at this; exact this
    exact hc.2.2 ⟨b, j, hjv, h1, h2, hlb', hlj'⟩
  | none =>
    rintro ⟨i, hiv, hli⟩
    have hli' : lE' i = true := by
      have := hE i; rw [hli] at this; exact this
    obtain ⟨w, hw⟩ := rec.exists_activeWinner_of_in lE' lB' ⟨i, hiv, hli'⟩
    exact hc w hw

/-- Completeness direction of Lemma A.3 (Active): every ActiveWorld is achievable! -/
theorem activeWorld_achievable {lE : Fin k → Label} {lB : Fin m → Label}
    {c : Option (Fin k)} (hc : rec.ActiveWorld lE lB c) :
    ∃ (lE' : Fin k → Bool) (lB' : Fin m → Bool),
      (∀ i, inGamma (lE' i) (lE i)) ∧
      (∀ b, inGamma (lB' b) (lB b)) ∧
      rec.ActiveChoice2 lE' lB' c := by
  cases c with
  | some i =>
    -- Set entry i to true (valid since lE i ≠ .out), and set all other entries & bars
    -- to their lower completion (only definitely-IN items are true), preventing any
    -- non-definite suppression of i!
    let lE' : Fin k → Bool := fun j => if j = i then true else (lE j).lower
    let lB' : Fin m → Bool := fun b => (lB b).lower
    refine ⟨lE', lB', ?_, fun b => (lB b).lower_mem, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj
        simpa [lE'] using (true_mem_iff _).mpr hc.2.1
      · simpa [lE', hj] using (lE j).lower_mem
    · refine ⟨hc.1, by simp [lE'], ?_⟩
      rintro ⟨b, j, hjv, h1, h2, hlb, hlj⟩
      have hne : j ≠ i := fun h => by subst h; omega
      have hlb_in : lB b = .in_ := by simpa [lB', Label.lower] using hlb
      have hlj_in : lE j = .in_ := by simpa [lE', hne, Label.lower] using hlj
      exact hc.2.2 ⟨b, j, hjv, h1, h2, hlb_in, hlj_in⟩
  | none =>
    -- Every non-MISSING entry has lE i ≠ .in_, so lower completion makes all val entries false!
    refine ⟨fun i => (lE i).lower, fun b => (lB b).lower,
      fun i => (lE i).lower_mem, fun b => (lB b).lower_mem, ?_⟩
    intro i hi
    have hli_in : lE i = .in_ := by simpa [Label.lower] using hi.2.1
    exact hc ⟨i, hi.1, hli_in⟩

/-- Headline Lemma A.3 (Active): exact 3-valued characterisation of Active Record worlds. -/
theorem lemma_A3_supersede_active (lE : Fin k → Label) (lB : Fin m → Label) :
    (∀ (lE' : Fin k → Bool) (lB' : Fin m → Bool),
      (∀ i, inGamma (lE' i) (lE i)) → (∀ b, inGamma (lB' b) (lB b)) →
      (∃ c, rec.ActiveChoice2 lE' lB' c) ∧
      (∀ c, rec.ActiveChoice2 lE' lB' c → rec.ActiveWorld lE lB c)) ∧
    (∀ c, rec.ActiveWorld lE lB c →
      ∃ (lE' : Fin k → Bool) (lB' : Fin m → Bool),
        (∀ i, inGamma (lE' i) (lE i)) ∧ (∀ b, inGamma (lB' b) (lB b)) ∧
        rec.ActiveChoice2 lE' lB' c) :=
  ⟨fun lE' lB' hE hB =>
      ⟨rec.activeChoice2_nonempty lE' lB', fun _ hc => rec.activeChoice2_subset_world hE hB hc⟩,
   fun _ hc => rec.activeWorld_achievable hc⟩

/-- Information monotonicity of ActiveWorld under entry/bar label refinement. -/
theorem activeWorld_refines {lE lE' : Fin k → Label} {lB lB' : Fin m → Label}
    (hE : ∀ i, refines (lE' i) (lE i)) (hB : ∀ b, refines (lB' b) (lB b))
    {c : Option (Fin k)} (hc : rec.ActiveWorld lE' lB' c) :
    rec.ActiveWorld lE lB c := by
  obtain ⟨e2, b2, he2, hb2, hch⟩ := rec.activeWorld_achievable hc
  exact rec.activeChoice2_subset_world (fun i => hE i _ (he2 i)) (fun b => hB b _ (hb2 b)) hch

/-- Computable list of Active worlds matching ActiveWorld. -/
def activeChoicesList (lE : Fin k → Label) (lB : Fin m → Label) : List (Option (Fin k)) :=
  let defSup (i : Fin k) : Bool :=
    (List.finRange m).any fun b =>
      (List.finRange k).any fun j =>
        rec.isVal j && decide ((rec.entries i).rank < (rec.bars b).rank) &&
        decide ((rec.bars b).rank < (rec.entries j).rank) &&
        (lB b).lower && (lE j).lower
  let surv := (List.finRange k).filter fun i =>
    rec.isVal i && (lE i).upper && !(defSup i)
  let nonEmpty := (List.finRange k).any fun i => rec.isVal i && (lE i).lower
  surv.map some ++ if nonEmpty then [] else [none]

@[simp] theorem mem_activeChoicesList (lE : Fin k → Label) (lB : Fin m → Label)
    (c : Option (Fin k)) :
    c ∈ rec.activeChoicesList lE lB ↔ rec.ActiveWorld lE lB c := by
  cases c with
  | some i =>
    simp [activeChoicesList, ActiveWorld, activeSurvivor, defSuppressed,
      Label.lower, Label.upper, List.any_eq_true, Bool.and_eq_true, and_assoc]
    constructor
    · rintro ⟨a, h1, h2, h3, rfl⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨i, h1, h2, h3, rfl⟩
  | none =>
    simp [activeChoicesList, ActiveWorld, activeNonEmpty, Label.lower, List.any_eq_true]

theorem activeChoicesList_ne_nil (lE : Fin k → Label) (lB : Fin m → Label) :
    rec.activeChoicesList lE lB ≠ [] := by
  obtain ⟨c, hc⟩ := rec.activeChoice2_nonempty (fun i => (lE i).lower) (fun b => (lB b).lower)
  have hw := rec.activeChoice2_subset_world (fun i => (lE i).lower_mem) (fun b => (lB b).lower_mem) hc
  have hmem := (rec.mem_activeChoicesList lE lB c).mpr hw
  intro hnil
  rw [hnil] at hmem
  cases hmem

/-- 3-valued Active RecordGate evaluator for arbitrary abstract pure classifier phi. -/
def activeGateLabel (q : RecordTemplate) (lE : Fin k → Label) (lB : Fin m → Label)
    (phi : Fin k → Label) : Label :=
  q.toActiveHub.label (rec.activeChoicesList lE lB) phi

/-- Exactness of 3-valued Active RecordGate evaluation over all completions! -/
theorem activeGateLabel_exact (q : RecordTemplate) (lE : Fin k → Label) (lB : Fin m → Label)
    (phi : Fin k → Label) (b : Bool) :
    inGamma b (rec.activeGateLabel q lE lB phi) ↔
      ∃ (lE' : Fin k → Bool) (lB' : Fin m → Bool) (c : Option (Fin k)) (p : Fin k → Bool),
        (∀ i, inGamma (lE' i) (lE i)) ∧
        (∀ bar, inGamma (lB' bar) (lB bar)) ∧
        rec.ActiveChoice2 lE' lB' c ∧
        (∀ i, inGamma (p i) (phi i)) ∧
        q.toActiveHub.eval c p = b := by
  rw [activeGateLabel, HubTemplate.label_exact _ (rec.activeChoicesList_ne_nil lE lB)]
  constructor
  · rintro ⟨c, hc, p, hp, hev⟩
    have hw := (rec.mem_activeChoicesList lE lB c).mp hc
    obtain ⟨lE', lB', hE, hB, hch⟩ := rec.activeWorld_achievable hw
    exact ⟨lE', lB', c, p, hE, hB, hch, hp, hev⟩
  · rintro ⟨lE', lB', c, p, hE, hB, hch, hp, hev⟩
    have hw := rec.activeChoice2_subset_world hE hB hch
    exact ⟨c, (rec.mem_activeChoicesList lE lB c).mpr hw, p, hp, hev⟩

/-! ### History Scope & MISSING Completeness Isolation (Lemma A.3 History) -/

/-- Exact 2-valued History RecordGate truth under entry truths lE', classifier truth p,
    and unknown MISSING-gap completion g (used iff requireComplete = true). -/
def historyGateEval2 (q : RecordTemplate) (reqComp : Bool)
    (lE' : Fin k → Bool) (p : Fin k → Bool) (g : Fin k → Bool) : Bool :=
  let valIn (i : Fin k) : Bool := rec.isVal i && lE' i
  let gapIn (i : Fin k) : Bool := reqComp && (rec.entries i).isMissing && lE' i
  let anyPres : Bool :=
    (List.finRange k).any (fun i => valIn i || (gapIn i && g i))
  let anyGood : Bool :=
    (List.finRange k).any (fun i => (valIn i && p i) || (gapIn i && g i))
  let allGood : Bool :=
    ((List.finRange k).any (fun i => valIn i || gapIn i)) &&
    (List.finRange k).all (fun i =>
      (if valIn i then p i else true) && (if gapIn i then g i else true))
  match q with
  | .presence => anyPres
  | .absence => !anyPres
  | .any => anyGood
  | .none => !anyGood
  | .all => allGood

/-- Exact 3-valued History RecordGate evaluator (ignores all Supersede Bars!). -/
def historyGateLabel (q : RecordTemplate) (reqComp : Bool)
    (lE : Fin k → Label) (phi : Fin k → Label) : Label :=
  let hasOpenGap : Bool :=
    reqComp && (List.finRange k).any (fun i => (rec.entries i).isMissing && (lE i).upper)
  let cleanVal (i : Fin k) : Bool := rec.isVal i && (lE i).lower
  let survVal (i : Fin k) : Bool := rec.isVal i && (lE i).upper
  let anyClean : Bool := (List.finRange k).any cleanVal
  let anySurv : Bool := (List.finRange k).any survVal
  match q with
  | .presence => ofBounds anyClean (anySurv || hasOpenGap)
  | .absence => (ofBounds anyClean (anySurv || hasOpenGap)).complement
  | .any =>
    ofBounds
      ((List.finRange k).any (fun i => cleanVal i && (phi i).lower))
      (hasOpenGap || (List.finRange k).any (fun i => survVal i && (phi i).upper))
  | .none =>
    (ofBounds
      ((List.finRange k).any (fun i => cleanVal i && (phi i).lower))
      (hasOpenGap || (List.finRange k).any (fun i => survVal i && (phi i).upper))).complement
  | .all =>
    let lo : Bool :=
      !hasOpenGap && anyClean &&
      (List.finRange k).all (fun i => !survVal i || (phi i).lower)
    let hi : Bool :=
      (List.finRange k).all (fun i => !cleanVal i || (phi i).upper) &&
      (hasOpenGap || (List.finRange k).any (fun i => survVal i && (phi i).upper))
    ofBounds lo hi

/-- MISSING isolation theorem: when requireComplete = false, MISSING entries have ZERO
    effect on 3-valued History gate labels! -/
theorem missing_ignored_when_tolerant (q : RecordTemplate)
    (lE₁ lE₂ : Fin k → Label) (phi : Fin k → Label)
    (hAgree : ∀ i, rec.isVal i = true → lE₁ i = lE₂ i) :
    rec.historyGateLabel q false lE₁ phi = rec.historyGateLabel q false lE₂ phi := by
  have hClean : ∀ i, (rec.isVal i && (lE₁ i).lower) = (rec.isVal i && (lE₂ i).lower) := by
    intro i
    cases hv : rec.isVal i
    · rfl
    · simp [hAgree i hv]
  have hSurv : ∀ i, (rec.isVal i && (lE₁ i).upper) = (rec.isVal i && (lE₂ i).upper) := by
    intro i
    cases hv : rec.isVal i
    · rfl
    · simp [hAgree i hv]
  cases q <;> simp [historyGateLabel, hClean, hSurv]

private theorem history_presence_exact (reqComp : Bool)
    (lE : Fin k → Label) (phi : Fin k → Label) (b : Bool) :
    inGamma b (rec.historyGateLabel .presence reqComp lE phi) ↔
      ∃ (lE' : Fin k → Bool) (p : Fin k → Bool) (g : Fin k → Bool),
        (∀ i, inGamma (lE' i) (lE i)) ∧
        (∀ i, inGamma (p i) (phi i)) ∧
        rec.historyGateEval2 .presence reqComp lE' p g = b := by
  have hlu : ∀ l : Label, l.lower = true → l.upper = true := by
    intro l hl; cases l <;> simp_all [Label.lower, Label.upper]
  have hbo : (List.finRange k).any (fun i => rec.isVal i && (lE i).lower) = true →
      ((List.finRange k).any (fun i => rec.isVal i && (lE i).upper) ||
        (reqComp && (List.finRange k).any (fun i => (rec.entries i).isMissing && (lE i).upper))) = true := by
    intro h
    obtain ⟨i, hi, hv⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hv
    exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr
      ⟨i, hi, by simp [hv.1, hlu _ hv.2]⟩))
  rw [historyGateLabel, inGamma_ofBounds hbo]
  constructor
  · rintro ⟨hlo, hhi⟩
    cases b with
    | false =>
      have hnf : (List.finRange k).any (fun i => rec.isVal i && (lE i).lower) = false :=
        Bool.eq_false_iff.mpr fun h => Bool.noConfusion (hlo h)
      refine ⟨fun i => (lE i).lower, fun i => (phi i).lower, fun _ => false,
        fun i => (lE i).lower_mem, fun i => (phi i).lower_mem, ?_⟩
      simpa [historyGateEval2] using hnf
    | true =>
      refine ⟨fun i => (lE i).upper, fun i => (phi i).upper, fun _ => true,
        fun i => (lE i).upper_mem, fun i => (phi i).upper_mem, ?_⟩
      have ht := hhi rfl
      simp only [historyGateEval2, Bool.and_true, List.any_eq_true, Bool.or_eq_true,
        Bool.and_eq_true] at ht ⊢
      rcases ht with ⟨i, hi, hv, hu⟩ | ⟨hrc, i, hi, hm, hu⟩
      · exact ⟨i, hi, Or.inl ⟨hv, hu⟩⟩
      · exact ⟨i, hi, Or.inr ⟨⟨hrc, hm⟩, hu⟩⟩
  · rintro ⟨lE', p, g, hE, _, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h
      obtain ⟨i, hi, hv⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at hv
      have he' : lE' i = true := ((gamma_bounds (lE i) (lE' i)).mp (hE i)).1 hv.2
      exact List.any_eq_true.mpr ⟨i, hi, by simp [hv.1, he']⟩
    · intro h
      obtain ⟨i, hi, hor⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hor
      rcases hor with ⟨hv, he'⟩ | ⟨⟨⟨hrc, hm⟩, he'⟩, _⟩
      · have hu := ((gamma_bounds (lE i) (lE' i)).mp (hE i)).2 he'
        exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨i, hi, by simp [hv, hu]⟩))
      · have hu := ((gamma_bounds (lE i) (lE' i)).mp (hE i)).2 he'
        exact Bool.or_eq_true_iff.mpr
          (Or.inr (Bool.and_eq_true_iff.mpr ⟨hrc, List.any_eq_true.mpr ⟨i, hi, by simp [hm, hu]⟩⟩))

private theorem history_any_exact (reqComp : Bool)
    (lE : Fin k → Label) (phi : Fin k → Label) (b : Bool) :
    inGamma b (rec.historyGateLabel .any reqComp lE phi) ↔
      ∃ (lE' : Fin k → Bool) (p : Fin k → Bool) (g : Fin k → Bool),
        (∀ i, inGamma (lE' i) (lE i)) ∧
        (∀ i, inGamma (p i) (phi i)) ∧
        rec.historyGateEval2 .any reqComp lE' p g = b := by
  have hlu : ∀ l : Label, l.lower = true → l.upper = true := by
    intro l hl; cases l <;> simp_all [Label.lower, Label.upper]
  have hbo : (List.finRange k).any (fun i => rec.isVal i && (lE i).lower && (phi i).lower) = true →
      ((reqComp && (List.finRange k).any (fun i => (rec.entries i).isMissing && (lE i).upper)) ||
        (List.finRange k).any (fun i => rec.isVal i && (lE i).upper && (phi i).upper)) = true := by
    intro h
    obtain ⟨i, hi, hv⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hv
    exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
      ⟨i, hi, by simp [hv.1.1, hlu _ hv.1.2, hlu _ hv.2]⟩))
  rw [historyGateLabel, inGamma_ofBounds hbo]
  constructor
  · rintro ⟨hlo, hhi⟩
    cases b with
    | false =>
      have hnf : (List.finRange k).any (fun i => rec.isVal i && (lE i).lower && (phi i).lower) = false :=
        Bool.eq_false_iff.mpr fun h => Bool.noConfusion (hlo h)
      refine ⟨fun i => (lE i).lower, fun i => (phi i).lower, fun _ => false,
        fun i => (lE i).lower_mem, fun i => (phi i).lower_mem, ?_⟩
      simpa [historyGateEval2] using hnf
    | true =>
      refine ⟨fun i => (lE i).upper, fun i => (phi i).upper, fun _ => true,
        fun i => (lE i).upper_mem, fun i => (phi i).upper_mem, ?_⟩
      have ht := hhi rfl
      simp only [historyGateEval2, Bool.and_true, List.any_eq_true, Bool.or_eq_true,
        Bool.and_eq_true] at ht ⊢
      rcases ht with ⟨hrc, i, hi, hm, hu⟩ | ⟨i, hi, ⟨hv, hu⟩, hp⟩
      · exact ⟨i, hi, Or.inr ⟨⟨hrc, hm⟩, hu⟩⟩
      · exact ⟨i, hi, Or.inl ⟨⟨hv, hu⟩, hp⟩⟩
  · rintro ⟨lE', p, g, hE, hP, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h
      obtain ⟨i, hi, hv⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at hv
      have he' := ((gamma_bounds (lE i) (lE' i)).mp (hE i)).1 hv.1.2
      have hp' := ((gamma_bounds (phi i) (p i)).mp (hP i)).1 hv.2
      exact List.any_eq_true.mpr ⟨i, hi, by simp [hv.1.1, he', hp']⟩
    · intro h
      obtain ⟨i, hi, hor⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hor
      rcases hor with ⟨⟨hv, he'⟩, hp'⟩ | ⟨⟨⟨hrc, hm⟩, he'⟩, _⟩
      · have hu := ((gamma_bounds (lE i) (lE' i)).mp (hE i)).2 he'
        have hpu := ((gamma_bounds (phi i) (p i)).mp (hP i)).2 hp'
        exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨i, hi, by simp [hv, hu, hpu]⟩))
      · have hu := ((gamma_bounds (lE i) (lE' i)).mp (hE i)).2 he'
        exact Bool.or_eq_true_iff.mpr
          (Or.inl (Bool.and_eq_true_iff.mpr ⟨hrc, List.any_eq_true.mpr ⟨i, hi, by simp [hm, hu]⟩⟩))

/-- Soundness & exactness of History RecordGate (Lemma A.3 History) for all 5 templates. -/
theorem lemma_A3_history (q : RecordTemplate) (reqComp : Bool)
    (lE : Fin k → Label) (phi : Fin k → Label) (b : Bool) :
    inGamma b (rec.historyGateLabel q reqComp lE phi) ↔
      ∃ (lE' : Fin k → Bool) (p : Fin k → Bool) (g : Fin k → Bool),
        (∀ i, inGamma (lE' i) (lE i)) ∧
        (∀ i, inGamma (p i) (phi i)) ∧
        rec.historyGateEval2 q reqComp lE' p g = b := by
  have hlu : ∀ l : Label, l.lower = true → l.upper = true := by
    intro l hl; cases l <;> simp_all [Label.lower, Label.upper]
  cases q with
  | presence => exact rec.history_presence_exact reqComp lE phi b
  | absence =>
    have hpres := rec.history_presence_exact reqComp lE phi (!b)
    simpa [historyGateLabel, historyGateEval2, HubTemplate.gamma_complement_right,
      Bool.not_eq_eq_eq_not] using hpres
  | any => exact rec.history_any_exact reqComp lE phi b
  | none =>
    have hany := rec.history_any_exact reqComp lE phi (!b)
    simpa [historyGateLabel, historyGateEval2, HubTemplate.gamma_complement_right,
      Bool.not_eq_eq_eq_not] using hany
  | all =>
    have hbo : (!(reqComp && (List.finRange k).any (fun i => (rec.entries i).isMissing && (lE i).upper)) &&
        (List.finRange k).any (fun i => rec.isVal i && (lE i).lower) &&
        (List.finRange k).all (fun i => !(rec.isVal i && (lE i).upper) || (phi i).lower)) = true →
        ((List.finRange k).all (fun i => !(rec.isVal i && (lE i).lower) || (phi i).upper) &&
          ((reqComp && (List.finRange k).any (fun i => (rec.entries i).isMissing && (lE i).upper)) ||
            (List.finRange k).any (fun i => rec.isVal i && (lE i).upper && (phi i).upper))) = true := by
      intro h
      simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h ⊢
      obtain ⟨⟨_, ⟨i0, hi0, hv0, hl0⟩⟩, hall⟩ := h
      refine ⟨?_, Or.inr ⟨i0, hi0, ⟨hv0, hlu _ hl0⟩, ?_⟩⟩
      · intro j hj
        by_cases hcj : rec.isVal j = true ∧ (lE j).lower = true
        · have hj' := hall j hj
          rcases hj' with hnot | hpl
          · simp [hcj.1, hlu _ hcj.2] at hnot
          · exact Or.inr (hlu _ hpl)
        · left
          cases hvj : rec.isVal j <;> cases hlj : (lE j).lower <;> simp_all
      · have h0 := hall i0 hi0
        rcases h0 with hnot | hpl
        · simp [hv0, hlu _ hl0] at hnot
        · exact hlu _ hpl
    rw [historyGateLabel, inGamma_ofBounds hbo]
    constructor
    · rintro ⟨hlo, hhi⟩
      cases b with
      | false =>
        by_cases hgap : reqComp = true ∧ ∃ i, (rec.entries i).isMissing = true ∧ (lE i).upper = true
        · obtain ⟨hrc, ig, hmg, hug⟩ := hgap
          let lE' : Fin k → Bool := fun j => if j = ig then true else (lE j).lower
          refine ⟨lE', fun i => (phi i).lower, fun _ => false, ?_, fun i => (phi i).lower_mem, ?_⟩
          · intro j
            by_cases hj : j = ig
            · subst hj; simpa [lE'] using (true_mem_iff _).mpr (by simpa [Label.upper] using hug)
            · simpa [lE', hj] using (lE j).lower_mem
          · simp only [historyGateEval2, Bool.and_eq_false_iff, List.all_eq_false]
            right
            refine ⟨ig, List.mem_finRange ig, ?_⟩
            simp [lE', hrc, hmg]
        · by_cases hclean : ∃ i, rec.isVal i = true ∧ (lE i).lower = true
          · have hne : ∃ i, rec.isVal i = true ∧ (lE i).upper = true ∧ (phi i).lower = false := by
              apply Classical.byContradiction
              intro hno
              have ht : (!(reqComp && (List.finRange k).any (fun i => (rec.entries i).isMissing && (lE i).upper)) &&
                  (List.finRange k).any (fun i => rec.isVal i && (lE i).lower) &&
                  (List.finRange k).all (fun i => !(rec.isVal i && (lE i).upper) || (phi i).lower)) = true := by
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.all_eq_true,
                  Bool.or_eq_true]
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · cases hrc : reqComp
                  · simp
                  · simp only [Bool.true_and, List.any_eq_false, Bool.and_eq_true, not_and]
                    intro j _ hmj huj
                    exact hgap ⟨hrc, j, hmj, huj⟩
                · obtain ⟨i, hv, hl⟩ := hclean
                  exact ⟨i, List.mem_finRange i, hv, hl⟩
                · intro j _
                  by_cases hsv : rec.isVal j = true ∧ (lE j).upper = true
                  · right
                    exact Bool.eq_true_of_ne_false fun hf => hno ⟨j, hsv.1, hsv.2, hf⟩
                  · left
                    cases hvj : rec.isVal j <;> cases huj : (lE j).upper <;> simp_all
              exact Bool.noConfusion (hlo ht)
            obtain ⟨ib, hvb, hub, hpb⟩ := hne
            let lE' : Fin k → Bool := fun j => if j = ib then true else (lE j).lower
            refine ⟨lE', fun i => (phi i).lower, fun _ => false, ?_, fun i => (phi i).lower_mem, ?_⟩
            · intro j
              by_cases hj : j = ib
              · subst hj; simpa [lE'] using (true_mem_iff _).mpr (by simpa [Label.upper] using hub)
              · simpa [lE', hj] using (lE j).lower_mem
            · simp only [historyGateEval2, Bool.and_eq_false_iff, List.all_eq_false]
              right
              refine ⟨ib, List.mem_finRange ib, ?_⟩
              simp [lE', hvb, hpb]
          · refine ⟨fun i => (lE i).lower, fun i => (phi i).lower, fun _ => false,
              fun i => (lE i).lower_mem, fun i => (phi i).lower_mem, ?_⟩
            by_cases hgap2 : (List.finRange k).any (fun i =>
                (rec.isVal i && (lE i).lower) || (reqComp && (rec.entries i).isMissing && (lE i).lower)) = true
            · obtain ⟨ig, hig, hor⟩ := List.any_eq_true.mp hgap2
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hor
              rcases hor with ⟨hv, hl⟩ | ⟨⟨hrc, hm⟩, hl⟩
              · exact absurd ⟨ig, hv, hl⟩ hclean
              · simp only [historyGateEval2, Bool.and_eq_false_iff, List.all_eq_false]
                right
                exact ⟨ig, hig, by simp [hrc, hm, hl]⟩
            · simp [historyGateEval2, Bool.eq_false_iff.mpr hgap2]
      | true =>
        have ht := hhi rfl
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.any_eq_true] at ht
        obtain ⟨hCleanOk, hExists⟩ := ht
        have hCleanHelper : ∀ j, j ∈ List.finRange k →
            (if (rec.isVal j && (lE j).lower) = true then (phi j).upper else true) = true := by
          intro j hj
          cases hvj : rec.isVal j
          · simp
          · cases hlj : (lE j).lower
            · simp
            · rcases hCleanOk j hj with hnot | hpu
              · simp [hvj, hlj] at hnot
              · simp [hpu]
        rcases hExists with ⟨hrc, ig, _, hmg, hug⟩ | ⟨iw, _, ⟨hvw, huw⟩, hpw⟩
        · let lE' : Fin k → Bool := fun j => if j = ig then true else (lE j).lower
          refine ⟨lE', fun i => (phi i).upper, fun _ => true, ?_, fun i => (phi i).upper_mem, ?_⟩
          · intro j
            by_cases hj : j = ig
            · subst hj; simpa [lE'] using (true_mem_iff _).mpr (by simpa [Label.upper] using hug)
            · simpa [lE', hj] using (lE j).lower_mem
          · simp only [historyGateEval2, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
              Bool.or_eq_true]
            refine ⟨⟨ig, List.mem_finRange ig, Or.inr (by simp [lE', hrc, hmg])⟩, ?_⟩
            intro j hj
            refine ⟨?_, by simp⟩
            by_cases hjg : j = ig
            · subst hjg; simp [isVal, hmg]
            · simp only [lE', hjg, ↓reduceIte]
              simpa [Bool.and_eq_true] using hCleanHelper j hj
        · let lE' : Fin k → Bool := fun j => if j = iw then true else (lE j).lower
          refine ⟨lE', fun i => (phi i).upper, fun _ => true, ?_, fun i => (phi i).upper_mem, ?_⟩
          · intro j
            by_cases hj : j = iw
            · subst hj; simpa [lE'] using (true_mem_iff _).mpr (by simpa [Label.upper] using huw)
            · simpa [lE', hj] using (lE j).lower_mem
          · simp only [historyGateEval2, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
              Bool.or_eq_true]
            refine ⟨⟨iw, List.mem_finRange iw, Or.inl (by simp [lE', hvw])⟩, ?_⟩
            intro j hj
            refine ⟨?_, by simp⟩
            by_cases hjw : j = iw
            · subst hjw; simp [lE', hvw, hpw]
            · simp only [lE', hjw, ↓reduceIte]
              simpa [Bool.and_eq_true] using hCleanHelper j hj
    · rintro ⟨lE', p, g, hE, hP, rfl⟩
      refine ⟨?_, ?_⟩
      · intro h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.all_eq_true,
          Bool.or_eq_true] at h
        obtain ⟨⟨hNoGap, ⟨i0, hi0, hv0, hl0⟩⟩, hall⟩ := h
        have he0 := ((gamma_bounds (lE i0) (lE' i0)).mp (hE i0)).1 hl0
        simp only [historyGateEval2, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
          Bool.or_eq_true]
        refine ⟨⟨i0, hi0, Or.inl ⟨hv0, he0⟩⟩, ?_⟩
        intro j hj
        refine ⟨?_, ?_⟩
        · cases hv1 : rec.isVal j
          · simp
          · cases hv2 : lE' j
            · simp
            · have huj := ((gamma_bounds (lE j) (lE' j)).mp (hE j)).2 hv2
              rcases hall j hj with hnot | hpl
              · simp [hv1, huj] at hnot
              · have hpj := ((gamma_bounds (phi j) (p j)).mp (hP j)).1 hpl
                simp [hpj]
        · cases hrc : reqComp
          · simp
          · cases hmj : (rec.entries j).isMissing
            · simp
            · cases hlj : lE' j
              · simp
              · have huj := ((gamma_bounds (lE j) (lE' j)).mp (hE j)).2 hlj
                have hcontra : (reqComp && (List.finRange k).any (fun i => (rec.entries i).isMissing && (lE i).upper)) = true := by
                  simp only [Bool.and_eq_true, List.any_eq_true]
                  exact ⟨hrc, j, hj, hmj, huj⟩
                exact absurd (hNoGap.symm.trans hcontra) (by decide)
      · intro h
        simp only [historyGateEval2, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
          Bool.or_eq_true] at h
        obtain ⟨⟨iw, hiw, hpres⟩, hall⟩ := h
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.any_eq_true]
        refine ⟨?_, ?_⟩
        · intro j hj
          cases hvj : rec.isVal j
          · left; simp
          · cases hlj : (lE j).lower
            · left; simp
            · right
              have hej := ((gamma_bounds (lE j) (lE' j)).mp (hE j)).1 hlj
              have hok := (hall j hj).1
              simp only [hvj, hej] at hok
              exact ((gamma_bounds (phi j) (p j)).mp (hP j)).2 hok
        · rcases hpres with ⟨hv, he⟩ | ⟨⟨hrc, hm⟩, he⟩
          · right
            have hu := ((gamma_bounds (lE iw) (lE' iw)).mp (hE iw)).2 he
            have hok := (hall iw hiw).1
            simp only [hv, he] at hok
            have hpu := ((gamma_bounds (phi iw) (p iw)).mp (hP iw)).2 hok
            exact ⟨iw, hiw, ⟨hv, hu⟩, hpu⟩
          · left
            have hu := ((gamma_bounds (lE iw) (lE' iw)).mp (hE iw)).2 he
            exact ⟨hrc, iw, hiw, hm, hu⟩

end RecordSpec
end Decaf
