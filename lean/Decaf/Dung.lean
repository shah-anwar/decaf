import Decaf.Label
import Std

namespace Decaf

/-- A finite Dung framework with a decidable attack relation. -/
structure DungAF (V : Type) where
  vertices : List V
  covers : ∀ v, v ∈ vertices
  att : V → V → Prop
  decidableAtt : DecidableRel att

namespace DungAF

variable {V : Type} (F : DungAF V)

def Subset (E E' : V → Prop) : Prop := ∀ x, E x → E' x

def ConflictFree (E : V → Prop) : Prop := ∀ x y, E x → E y → ¬ F.att x y

def Attacked (E : V → Prop) (x : V) : Prop := ∃ y, E y ∧ F.att y x

def Defends (E : V → Prop) (x : V) : Prop := ∀ y, F.att y x → F.Attacked E y

def Admissible (E : V → Prop) : Prop :=
  F.ConflictFree E ∧ ∀ x, E x → F.Defends E x

def Preferred (E : V → Prop) : Prop :=
  F.Admissible E ∧ ∀ E', F.Admissible E' → Subset E E' → Subset E' E

def Stable (E : V → Prop) : Prop :=
  F.ConflictFree E ∧ ∀ x, ¬ E x → F.Attacked E x

def MaximalConflictFree (E : V → Prop) : Prop :=
  F.ConflictFree E ∧ ∀ E', F.ConflictFree E' → Subset E E' → Subset E' E

def sceptPrefIn (x : V) : Prop := ∀ E, F.Preferred E → E x
def sceptPrefOut (x : V) : Prop := ∀ E, F.Preferred E → F.Attacked E x

def Symmetric : Prop := ∀ x y, F.att x y → F.att y x
def Irreflexive : Prop := ∀ x, ¬ F.att x x

def Insert (E : V → Prop) (x : V) : V → Prop := fun y => E y ∨ y = x

theorem conflict_free_insert {E : V → Prop} {x : V} (hE : F.ConflictFree E)
    (hx : ¬ F.att x x) (h1 : ∀ y, E y → ¬ F.att y x)
    (h2 : ∀ y, E y → ¬ F.att x y) : F.ConflictFree (Insert E x) := by
  rintro y z (hy | rfl) (hz | rfl)
  · exact hE y z hy hz
  · exact h1 y hy
  · exact h2 z hz
  · exact hx

theorem symmetric_cf_admissible (h : F.Symmetric) {E : V → Prop}
    (hE : F.ConflictFree E) : F.Admissible E := by
  exact ⟨hE, fun x hx y hy => ⟨x, hx, h y x hy⟩⟩

theorem symmetric_preferred_iff_maximal_cf (h : F.Symmetric) (E : V → Prop) :
    F.Preferred E ↔ F.MaximalConflictFree E := by
  constructor
  · intro hp
    exact ⟨hp.1.1, fun E' he hs => hp.2 E' (F.symmetric_cf_admissible h he) hs⟩
  · intro hm
    exact ⟨F.symmetric_cf_admissible h hm.1, fun E' he hs => hm.2 E' he.1 hs⟩

theorem symmetric_preferred_is_stable (h : F.Symmetric) (hloop : F.Irreflexive)
    {E : V → Prop} (hE : F.Preferred E) : F.Stable E := by
  classical
  have hm := (F.symmetric_preferred_iff_maximal_cf h E).mp hE
  refine ⟨hm.1, ?_⟩
  intro x hx
  apply Classical.byContradiction
  intro hna
  have hcf := F.conflict_free_insert hm.1 (hloop x)
    (fun y hy ha => hna ⟨y, hy, ha⟩) (fun y hy ha => hna ⟨y, hy, h x y ha⟩)
  exact hx (hm.2 (Insert E x) hcf (fun _ hy => Or.inl hy) x (Or.inr rfl))

theorem stable_preferred {E : V → Prop} (hE : F.Stable E) : F.Preferred E := by
  classical
  refine ⟨⟨hE.1, ?_⟩, ?_⟩
  · intro x hx y hy
    exact hE.2 y (fun hey => hE.1 y x hey hx hy)
  · intro E' ha hs x hx
    exact Classical.byContradiction fun hn => by
      obtain ⟨y, hy, ha'⟩ := hE.2 x hn
      exact ha.1 y x (hs y hy) hx ha'

/-- A two-valued reinstatement labelling is exactly the indicator of a
stable extension. -/
def Reinstates (l : V → Bool) : Prop :=
  ∀ x, l x = true ↔ ∀ y, F.att y x → l y = false

theorem reinstates_iff_stable (l : V → Bool) :
    F.Reinstates l ↔ F.Stable (fun x => l x = true) := by
  constructor
  · intro h
    refine ⟨fun x y hx hy ha =>
      Bool.noConfusion ((((h y).mp hy) x ha).symm.trans hx), ?_⟩
    intro x hx
    exact Classical.byContradiction fun hn =>
      hx ((h x).mpr (fun y ha => Bool.eq_false_iff.mpr fun hy => hn ⟨y, hy, ha⟩))
  · intro h x
    refine ⟨fun hx y hy => Bool.eq_false_iff.mpr fun hY => h.1 y x hY hx hy, ?_⟩
    intro hx
    apply Bool.eq_true_of_ne_false
    intro hf
    obtain ⟨y, hy, ha⟩ := h.2 x (fun ht => Bool.noConfusion (hf.symm.trans ht))
    exact Bool.noConfusion ((hx y ha).symm.trans hy)

/-- The standard Dung definitions on the induced residual subframework,
using predicates on the ambient vertex type for its extensions. -/
def AdmissibleWithin (D E : V → Prop) : Prop :=
  Subset E D ∧ F.ConflictFree E ∧ ∀ x, E x → ∀ y, D y → F.att y x →
    ∃ z, E z ∧ F.att z y

def PreferredWithin (D E : V → Prop) : Prop :=
  F.AdmissibleWithin D E ∧
    ∀ E', F.AdmissibleWithin D E' → Subset E E' → Subset E' E

def StableWithin (D E : V → Prop) : Prop :=
  Subset E D ∧ F.ConflictFree E ∧ ∀ x, D x → ¬ E x → F.Attacked E x

theorem stableWithin_preferredWithin {D E : V → Prop} (hs : F.StableWithin D E) :
    F.PreferredWithin D E := by
  classical
  refine ⟨⟨hs.1, hs.2.1, fun x hx y hy ha => hs.2.2 y hy
    (fun hy' => hs.2.1 y x hy' hx ha)⟩, ?_⟩
  intro E' hE' hsub x hx
  exact Classical.byContradiction fun hn => by
    obtain ⟨a, ha, hax⟩ := hs.2.2 x (hE'.1 x hx) hn
    exact hE'.2.1 a x (hsub a ha) hx hax

theorem preferredWithin_stableWithin {D E : V → Prop}
    (hSym : ∀ a b, D a → D b → F.att a b → F.att b a) (hLoop : F.Irreflexive)
    (hp : F.PreferredWithin D E) : F.StableWithin D E := by
  classical
  have ⟨hs, hc, _⟩ := hp.1
  refine ⟨hs, hc, ?_⟩
  intro x hd hx
  apply Classical.byContradiction
  intro hn
  have hsub : Subset (Insert E x) D := by
    rintro y (hy | rfl)
    · exact hs y hy
    · exact hd
  have hcf := F.conflict_free_insert hc (hLoop x)
    (fun y hy ha => hn ⟨y, hy, ha⟩)
    (fun y hy ha => hn ⟨y, hy, hSym x y hd (hs y hy) ha⟩)
  have hAdm : F.AdmissibleWithin D (Insert E x) :=
    ⟨hsub, hcf, fun y hy z hz ha => ⟨y, hy, hSym z y hz (hsub y hy) ha⟩⟩
  exact hx (hp.2 _ hAdm (fun _ hy => Or.inl hy) x (Or.inr rfl))

def LayerOrder (rank : V → Nat) : Prop := ∀ x y, F.att x y → rank x ≤ rank y
def LayerSymmetry (rank : V → Nat) : Prop :=
  ∀ x y, rank x = rank y → F.att x y → F.att y x

def Slice (rank : V → Nat) (E : V → Prop) (i : Nat) : V → Prop :=
  fun x => E x ∧ rank x = i

def Residual (rank : V → Nat) (E : V → Prop) (i : Nat) : V → Prop :=
  fun x => rank x = i ∧ ¬ F.Attacked (fun y => E y ∧ rank y < i) x

theorem preferred_stable_of_layers {rank : V → Nat} (hO : F.LayerOrder rank)
    (hS : F.LayerSymmetry rank) (hL : F.Irreflexive) {E : V → Prop} (hE : F.Preferred E) :
    F.Stable E := by
  classical
  refine ⟨hE.1.1, ?_⟩
  have h (i : Nat) : ∀ x, rank x = i → ¬ E x → F.Attacked E x := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro x hx hxE
      apply Classical.byContradiction
      intro hno
      have hn1 (z) (hz : E z) : ¬ F.att z x := fun ha => hno ⟨z, hz, ha⟩
      have hn2 (z) (hz : E z) : ¬ F.att x z := fun ha => hno (hE.1.2 z hz x ha)
      have hcf := F.conflict_free_insert hE.1.1 (hL x) hn1 hn2
      have hA : F.Admissible (Insert E x) := by
        refine ⟨hcf, ?_⟩
        rintro u (hu | rfl) y hy
        · obtain ⟨z, hz, ha⟩ := hE.1.2 u hu y hy
          exact ⟨z, Or.inl hz, ha⟩
        · have hle := hO y u hy
          by_cases hs : rank y = rank u
          · exact ⟨u, Or.inr rfl, hS y u hs hy⟩
          · have hi : rank y < i := by omega
            have hn : ¬ E y := fun hEy => hn1 y hEy hy
            obtain ⟨z, hz, ha⟩ := ih (rank y) hi y rfl hn
            exact ⟨z, Or.inl hz, ha⟩
      exact hxE (hE.2 _ hA (fun _ hz => Or.inl hz) x (Or.inr rfl))
  exact fun x => h (rank x) x rfl

theorem stable_slice {rank : V → Nat} (hO : F.LayerOrder rank)
    {E : V → Prop} (hE : F.Stable E) (i : Nat) :
    F.StableWithin (F.Residual rank E i) (Slice rank E i) := by
  refine ⟨?_, fun x y hx hy => hE.1 x y hx.1 hy.1, ?_⟩
  · rintro x ⟨hx, hi⟩
    exact ⟨hi, fun ⟨y, hy, ha⟩ => hE.1 y x hy.1 hx ha⟩
  · rintro x ⟨hi, hnot⟩ hn
    have hnx : ¬ E x := fun hx => hn ⟨hx, hi⟩
    obtain ⟨y, hy, ha⟩ := hE.2 x hnx
    have hl := hO y x ha
    have hge : ¬ rank y < i := fun hlt => hnot ⟨y, ⟨hy, hlt⟩, ha⟩
    exact ⟨y, ⟨hy, by omega⟩, ha⟩

theorem stable_of_slices {rank : V → Nat} (hO : F.LayerOrder rank)
    {E : V → Prop} (hs : ∀ i, F.StableWithin (F.Residual rank E i) (Slice rank E i)) :
    F.Stable E := by
  classical
  constructor
  · intro x y hx hy ha
    have hle := hO x y ha
    by_cases h : rank x = rank y
    · exact (hs (rank y)).2.1 x y ⟨hx, h⟩ ⟨hy, rfl⟩ ha
    · exact ((hs (rank y)).1 y ⟨hy, rfl⟩).2 ⟨x, ⟨hx, by omega⟩, ha⟩
  · intro x hx
    by_cases ha : F.Attacked (fun y => E y ∧ rank y < rank x) x
    · obtain ⟨y, hy, ha⟩ := ha
      exact ⟨y, hy.1, ha⟩
    · obtain ⟨y, hy, hya⟩ := (hs (rank x)).2.2 x ⟨rfl, ha⟩ (fun h => hx h.1)
      exact ⟨y, hy.1, hya⟩

/-- SCC recursion with the residual formed by deleting arguments defeated
by earlier layers. Symmetric layers ensure every surviving omitted vertex
is defeated, so an undecided earlier attacker cannot be lost at the cut. -/
theorem scc_recursive_preferred {rank : V → Nat} (hO : F.LayerOrder rank)
    (hS : F.LayerSymmetry rank) (hL : F.Irreflexive) (E : V → Prop) :
    F.Preferred E ↔ ∀ i, F.PreferredWithin (F.Residual rank E i) (Slice rank E i) := by
  constructor
  · intro h i
    exact F.stableWithin_preferredWithin (F.stable_slice hO
      (F.preferred_stable_of_layers hO hS hL h) i)
  · intro h
    apply F.stable_preferred (F.stable_of_slices hO ?_)
    intro i
    exact F.preferredWithin_stableWithin (fun x y hx hy => hS x y (hx.1.trans hy.1.symm))
      hL (h i)

end DungAF

export DungAF (ConflictFree Defends Admissible Preferred Stable sceptPrefIn sceptPrefOut
  symmetric_preferred_iff_maximal_cf symmetric_preferred_is_stable scc_recursive_preferred)

end Decaf

namespace Decaf.DungAF

variable {V : Type} (F : Decaf.DungAF V)

/-- The first-principles stability argument also works with a lexicographic
order on layer keys. An attack in a layer must be mutual. -/
theorem preferred_stable_of_order {α : Type} {lt : α → α → Prop} (wf : WellFounded lt)
    (rank : V → α) (hEdges : ∀ x y, F.att x y →
      lt (rank x) (rank y) ∨ (rank x = rank y ∧ F.att y x))
    (hLoop : F.Irreflexive) {E : V → Prop} (hE : F.Preferred E) : F.Stable E := by
  classical
  refine ⟨hE.1.1, ?_⟩
  have h (i : α) : ∀ x, rank x = i → ¬ E x → F.Attacked E x := by
    induction i using wf.induction with
    | h i ih =>
      intro x hx hxE
      apply Classical.byContradiction
      intro hno
      have hn1 (z) (hz : E z) : ¬ F.att z x := fun ha => hno ⟨z, hz, ha⟩
      have hn2 (z) (hz : E z) : ¬ F.att x z := fun ha => hno (hE.1.2 z hz x ha)
      have hcf := F.conflict_free_insert hE.1.1 (hLoop x) hn1 hn2
      have hA : F.Admissible (Insert E x) := by
        refine ⟨hcf, ?_⟩
        rintro u (hu | rfl) y hy
        · obtain ⟨z, hz, ha⟩ := hE.1.2 u hu y hy
          exact ⟨z, Or.inl hz, ha⟩
        · rcases hEdges y u hy with hlt | ⟨_, hre⟩
          · have hn : ¬ E y := fun hey => hn1 y hey hy
            obtain ⟨z, hz, ha⟩ := ih (rank y) (hx ▸ hlt) y rfl hn
            exact ⟨z, Or.inl hz, ha⟩
          · exact ⟨u, Or.inr rfl, hre⟩
      exact hxE (hE.2 _ hA (fun _ hz => Or.inl hz) x (Or.inr rfl))
  exact fun x => h (rank x) x rfl

end Decaf.DungAF

namespace Decaf

private abbrev cycleTailAttack (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 3)

private abbrev cycleTail : DungAF (Fin 4) where
  vertices := List.finRange 4
  covers := List.mem_finRange
  att := cycleTailAttack
  decidableAtt _ _ := inferInstance

private def cycleTailLayer (v : Fin 4) : Nat := if v = 3 then 1 else 0

/-- A directed triangle has the empty preferred extension. Its
undefeated vertex 0 still attacks the singleton in the next layer. -/
theorem residual_without_layer_symmetry_counterexample :
    ∃ (F : DungAF (Fin 4)) (rank : Fin 4 → Nat) (E : Fin 4 → Prop),
      F.Irreflexive ∧ F.LayerOrder rank ∧ F.Preferred E ∧
      ¬ (∀ i, F.PreferredWithin (F.Residual rank E i) (DungAF.Slice rank E i)) := by
  let E (_ : Fin 4) := False
  have hE : cycleTail.Preferred E := by
    refine ⟨⟨fun _ _ h => False.elim h, fun _ h => False.elim h⟩, ?_⟩
    intro A hA _ x hx
    have h0 : ¬ A 0 := by
      intro h
      obtain ⟨z, hz, hh⟩ := hA.2 0 h 2 (by decide)
      have h' : ∀ v, cycleTailAttack v 2 → v = 1 := by decide
      rw [h' z hh] at hz
      exact hA.1 0 1 h hz (by decide)
    have h1 : ¬ A 1 := by
      intro h
      obtain ⟨z, hz, hh⟩ := hA.2 1 h 0 (by decide)
      have h' : ∀ v, cycleTailAttack v 0 → v = 2 := by decide
      rw [h' z hh] at hz
      exact hA.1 1 2 h hz (by decide)
    have h2 : ¬ A 2 := by
      intro h
      obtain ⟨z, hz, hh⟩ := hA.2 2 h 1 (by decide)
      have h' : ∀ v, cycleTailAttack v 1 → v = 0 := by decide
      rw [h' z hh] at hz
      exact h0 hz
    have h3 : ¬ A 3 := by
      intro h
      obtain ⟨z, hz, hh⟩ := hA.2 3 h 0 (by decide)
      have h' : ∀ v, cycleTailAttack v 0 → v = 2 := by decide
      rw [h' z hh] at hz
      exact h2 hz
    have hx' : ∀ v : Fin 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
    rcases hx' x with rfl | rfl | rfl | rfl
    · exact h0 hx
    · exact h1 hx
    · exact h2 hx
    · exact h3 hx
  refine ⟨cycleTail, cycleTailLayer, E, ?_, ?_, hE, ?_⟩
  · change ∀ v, ¬ cycleTailAttack v v
    decide
  · change ∀ x y, cycleTailAttack x y → cycleTailLayer x ≤ cycleTailLayer y
    decide
  · intro h
    let B (v : Fin 4) := v = 3
    have hB : cycleTail.AdmissibleWithin (cycleTail.Residual cycleTailLayer E 1) B := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        change x = 3 at hx
        subst x
        exact ⟨rfl, fun ⟨_, h, _⟩ => h.1⟩
      · intro x y hx hy
        change x = 3 at hx
        change y = 3 at hy
        subst x
        subst y
        change ¬ cycleTailAttack 3 3
        decide
      · intro x hx y hy hxy
        change x = 3 at hx
        subst x
        have he : ∀ v, cycleTailLayer v = 1 → v = 3 := by decide
        have hv := he y hy.1
        subst y
        have hn : ¬ cycleTailAttack 3 3 := by decide
        exact False.elim (hn hxy)
    exact ((h 1).2 B hB (fun _ h => False.elim h.1) 3 rfl).1

end Decaf

