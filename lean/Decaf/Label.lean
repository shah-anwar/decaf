/-
  Decaf/Label.lean
  Three-valued labels (IN / OUT / UNDEC), complement, concretisation γ, and refinement.
  Matches Section 2 and Appendix A of "DeCAF: Dependency–Choice Argumentation Frameworks".
-/

namespace Decaf

inductive Label where
  | in_
  | out
  | undec
  deriving DecidableEq, Repr, BEq

namespace Label

def complement : Label → Label
  | in_   => out
  | out   => in_
  | undec => undec

def ofBool : Bool → Label
  | true  => in_
  | false => out

/-- Membership in the concretisation γ(ℓ) ⊆ {true, false} (Appendix A). -/
def inGamma (b : Bool) : Label → Prop
  | in_   => b = true
  | out   => b = false
  | undec => True

instance (b : Bool) (l : Label) : Decidable (inGamma b l) := by
  cases l with
  | in_   => exact inferInstanceAs (Decidable (b = true))
  | out   => exact inferInstanceAs (Decidable (b = false))
  | undec => exact isTrue trivial

/-- Information refinement: l₁ refines l₂ iff γ(l₁) ⊆ γ(l₂). -/
def refines (l₁ l₂ : Label) : Prop :=
  ∀ b : Bool, inGamma b l₁ → inGamma b l₂

theorem complement_involutive (l : Label) : l.complement.complement = l := by
  cases l <;> rfl

theorem inGamma_ofBool (b₁ b₂ : Bool) : inGamma b₁ (ofBool b₂) ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [ofBool, inGamma]

theorem inGamma_complement (b : Bool) (l : Label) :
    inGamma (!b) l.complement ↔ inGamma b l := by
  cases b <;> cases l <;> simp [complement, inGamma]

theorem refines_refl (l : Label) : refines l l :=
  fun _ h => h

theorem refines_trans {l₁ l₂ l₃ : Label} (h₁ : refines l₁ l₂) (h₂ : refines l₂ l₃) :
    refines l₁ l₃ :=
  fun b hb => h₂ b (h₁ b hb)

theorem refines_undec (l : Label) : refines l Label.undec :=
  fun _ _ => trivial

theorem refines_complement {l₁ l₂ : Label} (h : refines l₁ l₂) :
    refines l₁.complement l₂.complement := by
  intro b hb
  have h1 : inGamma (!b) l₁ := by
    rw [← Bool.not_not b] at hb
    exact (inGamma_complement (!b) l₁).mp hb
  have h2 := h (!b) h1
  rw [← Bool.not_not b]
  exact (inGamma_complement (!b) l₂).mpr h2

theorem eq_of_inGamma_iff {l₁ l₂ : Label} (h : ∀ b, inGamma b l₁ ↔ inGamma b l₂) :
    l₁ = l₂ := by
  cases l₁ <;> cases l₂
  · rfl
  · exact absurd ((h true).mp rfl) (by decide)
  · exact absurd ((h false).mpr trivial) (by decide)
  · exact absurd ((h true).mpr rfl) (by decide)
  · rfl
  · exact absurd ((h true).mpr trivial) (by decide)
  · exact absurd ((h false).mp trivial) (by decide)
  · exact absurd ((h true).mp trivial) (by decide)
  · rfl

theorem decided_of_forall_inGamma (l : Label) (b : Bool)
    (h : ∀ b', inGamma b' l → b' = b) : l = ofBool b := by
  apply eq_of_inGamma_iff
  intro b'
  rw [inGamma_ofBool]
  constructor
  · exact h b'
  · intro hb'
    subst hb'
    cases l with
    | in_ =>
      have := h true rfl
      simpa [inGamma] using this.symm
    | out =>
      have := h false rfl
      simpa [inGamma] using this.symm
    | undec =>
      trivial

end Label
end Decaf

namespace Decaf.Label

/-- The consensus of a nonempty set of Boolean observations. -/
noncomputable def consensus (p : Bool → Prop) : Label :=
  if @decide (p true) (Classical.propDecidable _) then
    if @decide (p false) (Classical.propDecidable _) then .undec else .in_
  else .out

theorem inGamma_consensus {p : Bool → Prop} (h : ∃ b, p b) (b : Bool) :
    inGamma b (consensus p) ↔ p b := by
  classical
  obtain ⟨c, hc⟩ := h
  cases b <;> cases c <;> by_cases ht : p true <;> by_cases hf : p false <;>
    simp_all [consensus, inGamma]

theorem gamma_nonempty (l : Label) : ∃ b, inGamma b l := by
  cases l
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩
  · exact ⟨false, trivial⟩

theorem true_mem_iff (l : Label) : inGamma true l ↔ l ≠ .out := by
  cases l <;> decide

theorem false_mem_iff (l : Label) : inGamma false l ↔ l ≠ .in_ := by
  cases l <;> decide

theorem eq_of_refines_decided {l : Label} {b : Bool}
    (h : refines l (ofBool b)) : l = ofBool b :=
  decided_of_forall_inGamma l b fun c hc => (inGamma_ofBool _ _).mp (h c hc)

end Decaf.Label

