import Decaf.Label
import Std

namespace Decaf

open Label

/-- The least and greatest Boolean completions, in the order false ≤ true. -/
def Label.lower (l : Label) : Bool := decide (l = .in_)
def Label.upper (l : Label) : Bool := decide (l ≠ .out)

theorem Label.lower_mem (l : Label) : inGamma l.lower l := by cases l <;> decide
theorem Label.upper_mem (l : Label) : inGamma l.upper l := by cases l <;> decide

theorem Label.gamma_bounds (l : Label) (b : Bool) :
    inGamma b l ↔ (l.lower = true → b = true) ∧ (b = true → l.upper = true) := by
  cases l <;> cases b <;> decide

/-- Label a Boolean computation from its minimum and maximum. -/
def Label.ofBounds (lo hi : Bool) : Label :=
  if lo then .in_ else if hi then .undec else .out

theorem Label.inGamma_ofBounds {lo hi b : Bool} (h : lo = true → hi = true) :
    inGamma b (ofBounds lo hi) ↔ (lo = true → b = true) ∧ (b = true → hi = true) := by
  cases lo <;> cases hi <;> cases b <;> simp_all [ofBounds, inGamma]

namespace Hub

variable {α : Type}

def S (l : α → Label) (x : α) : Prop := l x ≠ .out
def SIn (l : α → Label) (x : α) : Prop := l x = .in_
def Ex (l : α → Label) (e : Label) : Prop := (∃ x, SIn l x) ∧ e = .in_

def W (l : α → Label) (e : Label) : Option α → Prop
  | some x => S l x
  | none => ¬ Ex l e

def All (s : α → Bool) (e : Bool) : Option α → Prop
  | some x => s x = true
  | none => (∀ x, s x = false) ∨ e = false

theorem all_nonempty (s : α → Bool) (e : Bool) : ∃ c, All s e c := by
  classical
  by_cases h : ∃ x, s x = true
  · obtain ⟨x, hx⟩ := h
    exact ⟨some x, hx⟩
  · exact ⟨none, Or.inl fun x => Bool.eq_false_iff.mpr (fun hx => h ⟨x, hx⟩)⟩

theorem all_subset_W {l : α → Label} {e : Label} {s : α → Bool} {b : Bool}
    (hs : ∀ x, inGamma (s x) (l x)) (hb : inGamma b e) {c : Option α}
    (hc : All s b c) : W l e c := by
  cases c with
  | some x =>
    change s x = true at hc
    change l x ≠ .out
    exact (true_mem_iff _).mp (hc ▸ hs x)
  | none =>
    change ¬ Ex l e
    rintro ⟨⟨x, hx⟩, he⟩
    have hxs := hs x
    change l x = .in_ at hx
    rw [hx] at hxs
    rw [he] at hb
    exact hc.elim (fun h => Bool.noConfusion ((h x).symm.trans hxs))
      (fun h => Bool.noConfusion (h.symm.trans hb))

theorem W_achievable {l : α → Label} {e : Label} {c : Option α} (hc : W l e c) :
    ∃ (s : α → Bool) (b : Bool), (∀ x, inGamma (s x) (l x)) ∧
      inGamma b e ∧ All s b c := by
  classical
  cases c with
  | some x =>
    exact ⟨fun y => (l y).upper, e.lower, fun y => (l y).upper_mem, e.lower_mem,
      by simpa [All, Label.upper, W, S] using hc⟩
  | none =>
    change ¬ Ex l e at hc
    refine ⟨fun y => (l y).lower, e.lower, fun y => (l y).lower_mem, e.lower_mem, ?_⟩
    by_cases he : e = .in_
    · refine Or.inl fun x => ?_
      have hx : l x ≠ .in_ := fun h => hc ⟨⟨x, h⟩, he⟩
      simpa [Label.lower] using hx
    · exact Or.inr (by simpa [Label.lower] using he)

theorem W_nonempty (l : α → Label) (e : Label) : ∃ c, W l e c := by
  obtain ⟨c, hc⟩ := all_nonempty (fun x => (l x).lower) e.lower
  exact ⟨c, all_subset_W (fun x => (l x).lower_mem) e.lower_mem hc⟩

theorem W_refines {l l' : α → Label} {e e' : Label}
    (hl : ∀ x, refines (l' x) (l x)) (he : refines e' e) {c : Option α}
    (hc : W l' e' c) : W l e c := by
  obtain ⟨s, b, hs, hb, hall⟩ := W_achievable hc
  exact all_subset_W (fun x => hl x _ (hs x)) (he _ hb) hall

def choices {k : Nat} (l : Fin k → Label) (e : Label) : List (Option (Fin k)) :=
  ((List.finRange k).filter (fun x => (l x).upper)).map some ++
    if e.lower && (List.finRange k).any (fun x => (l x).lower) then [] else [none]

@[simp] theorem mem_choices {k : Nat} (l : Fin k → Label) (e : Label) (c : Option (Fin k)) :
    c ∈ choices l e ↔ W l e c := by
  cases c <;> simp [choices, W, S, SIn, Ex, Label.lower, Label.upper, List.any_eq_true]
  · by_cases h : e = .in_ <;> simp_all

end Hub

inductive HubTemplate where
  | all | presence | absence | absenceV
  deriving DecidableEq, Repr

namespace HubTemplate

variable {α : Type}

def eval (q : HubTemplate) (c : Option α) (v : α → Bool) : Bool :=
  match q with
  | .all => c.any v
  | .presence => c.isSome
  | .absence => c.isNone
  | .absenceV => !c.any v

def allLabels (choices : List (Option α)) (v : α → Label) : Label :=
  ofBounds (choices.all (fun c => c.any (fun x => (v x).lower)))
    (choices.any (fun c => c.any (fun x => (v x).upper)))

def label (q : HubTemplate) (choices : List (Option α)) (v : α → Label) : Label :=
  match q with
  | .all => allLabels choices v
  | .presence => allLabels choices (fun _ => .in_)
  | .absence => (allLabels choices (fun _ => .in_)).complement
  | .absenceV => (allLabels choices v).complement

private theorem allLabels_exact {choices : List (Option α)} (hn : choices ≠ [])
    (v : α → Label) (b : Bool) :
    inGamma b (allLabels choices v) ↔
      ∃ c ∈ choices, ∃ s : α → Bool, (∀ x, inGamma (s x) (v x)) ∧ c.any s = b := by
  have hbounds : choices.all (fun c => c.any (fun x => (v x).lower)) = true →
      choices.any (fun c => c.any (fun x => (v x).upper)) = true := by
    intro hall
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil choices hn
    have h := List.all_eq_true.mp hall c hc
    refine List.any_eq_true.mpr ⟨c, hc, ?_⟩
    cases c with
    | none => cases h
    | some x =>
      exact ((gamma_bounds (v x) ((v x).lower)).mp (v x).lower_mem).2 h
  rw [allLabels, inGamma_ofBounds hbounds]
  constructor
  · rintro ⟨hlo, hhi⟩
    cases b with
    | false =>
      have hf : choices.all (fun c => c.any (fun x => (v x).lower)) = false :=
        Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (hlo h))
      obtain ⟨c, hc, h⟩ := List.any_eq_true.mp (show choices.any
          (fun c => !c.any (fun x => (v x).lower)) = true by simpa using hf)
      exact ⟨c, hc, fun x => (v x).lower, fun x => (v x).lower_mem, by simpa using h⟩
    | true =>
      obtain ⟨c, hc, h⟩ := List.any_eq_true.mp (hhi rfl)
      exact ⟨c, hc, fun x => (v x).upper, fun x => (v x).upper_mem, h⟩
  · rintro ⟨c, hc, s, hs, rfl⟩
    cases c with
    | none =>
      exact ⟨fun h => List.all_eq_true.mp h _ hc, fun h => Bool.noConfusion h⟩
    | some x =>
      have hx := (gamma_bounds (v x) (s x)).mp (hs x)
      exact ⟨fun h => hx.1 (List.all_eq_true.mp h _ hc),
        fun h => List.any_eq_true.mpr ⟨some x, hc, hx.2 h⟩⟩

theorem gamma_complement_right (b : Bool) (l : Label) :
    inGamma b l.complement ↔ inGamma (!b) l := by
  simpa only [Bool.not_not] using inGamma_complement (!b) l

theorem label_exact (q : HubTemplate) {choices : List (Option α)} (hn : choices ≠ [])
    (v : α → Label) (b : Bool) :
    inGamma b (q.label choices v) ↔
      ∃ c ∈ choices, ∃ s : α → Bool, (∀ x, inGamma (s x) (v x)) ∧ q.eval c s = b := by
  cases q with
  | all => exact allLabels_exact hn v b
  | absenceV =>
    simpa [label, eval, gamma_complement_right] using
      (allLabels_exact hn v (!b))
  | presence | absence =>
    have hp (d : Bool) : inGamma d (allLabels choices (fun _ => .in_)) ↔
        ∃ c ∈ choices, c.isSome = d := by
      rw [allLabels_exact hn]
      constructor
      · rintro ⟨c, hc, s, hs, rfl⟩
        exact ⟨c, hc, by cases c <;> simp_all [inGamma]⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, hc, fun _ => true, fun _ => rfl, by cases c <;> rfl⟩
    first
    |
      exact
        (hp b).trans (show (∃ c ∈ choices, c.isSome = b) ↔
          ∃ c ∈ choices, ∃ s : α → Bool, (∀ x, inGamma (s x) (v x)) ∧ c.isSome = b from
          ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, fun x => (v x).lower, fun x => (v x).lower_mem, h⟩,
            fun ⟨c, hc, _, _, h⟩ => ⟨c, hc, h⟩⟩)
    |
      have hh : inGamma b (allLabels choices (fun _ => .in_)).complement ↔
          ∃ c ∈ choices, c.isNone = b := by
        rw [gamma_complement_right, hp]
        cases b <;> simp
      exact hh.trans ⟨fun ⟨c, hc, h⟩ =>
        ⟨c, hc, fun x => (v x).lower, fun x => (v x).lower_mem, h⟩,
        fun ⟨c, hc, _, _, h⟩ => ⟨c, hc, h⟩⟩

end HubTemplate

inductive DependencyTemplate where
  | all | any | none | atLeast (threshold : Nat) | wsum (threshold : Nat)
  deriving DecidableEq, Repr

/-- A template's inputs and nonnegative integral weights. For a rational WSUM,
clear denominators in the weights and threshold together. -/
structure DependencyGate (α : Type) where
  template : DependencyTemplate
  inputs : List (Nat × α)

namespace DependencyGate

variable {α : Type}

private def tally (v : α → Bool) : List (Nat × α) → Nat
  | [] => 0
  | (w, x) :: xs => (if v x then w else 0) + tally v xs

private theorem tally_mono {v v' : α → Bool} (h : ∀ x, v x = true → v' x = true)
    (xs : List (Nat × α)) : tally v xs ≤ tally v' xs := by
  induction xs with
  | nil => simp [tally]
  | cons e xs ih =>
    rcases e with ⟨w, x⟩
    simp only [tally]
    apply Nat.add_le_add _ ih
    cases hval : v x
    · simp
    · simp [h x hval]

private def unitWeights (g : DependencyGate α) : List (Nat × α) :=
  g.inputs.map (fun p => (1, p.2))

def positive (g : DependencyGate α) (v : α → Bool) : Bool :=
  match g.template with
  | .all => decide (g.inputs.length ≤ tally v g.unitWeights)
  | .any | .none => decide (1 ≤ tally v g.unitWeights)
  | .atLeast t => decide (t ≤ tally v g.unitWeights)
  | .wsum t => decide (t ≤ tally v g.inputs)

theorem positive_mono (g : DependencyGate α) {v v' : α → Bool}
    (h : ∀ x, v x = true → v' x = true) :
    g.positive v = true → g.positive v' = true := by
  cases g with
  | mk q inputs =>
    cases q <;> simp only [positive, decide_eq_true_eq] <;>
      exact fun ht => Nat.le_trans ht (tally_mono h _)

def eval (g : DependencyGate α) (v : α → Bool) : Bool :=
  if g.template = .none then !g.positive v else g.positive v

def label (g : DependencyGate α) (v : α → Label) : Label :=
  let p := ofBounds (g.positive fun x => (v x).lower) (g.positive fun x => (v x).upper)
  if g.template = .none then p.complement else p

theorem label_exact (g : DependencyGate α) (v : α → Label) (b : Bool) :
    inGamma b (g.label v) ↔ ∃ s : α → Bool, (∀ x, inGamma (s x) (v x)) ∧ g.eval s = b := by
  have hp (d : Bool) :
      inGamma d (ofBounds (g.positive fun x => (v x).lower)
        (g.positive fun x => (v x).upper)) ↔
      ∃ s : α → Bool, (∀ x, inGamma (s x) (v x)) ∧ g.positive s = d := by
    rw [inGamma_ofBounds (g.positive_mono fun x =>
      ((gamma_bounds (v x) (v x).lower).mp (v x).lower_mem).2)]
    constructor
    · rintro ⟨hlo, hhi⟩
      cases d with
      | false =>
        exact ⟨fun x => (v x).lower, fun x => (v x).lower_mem,
          Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (hlo h))⟩
      | true => exact ⟨fun x => (v x).upper, fun x => (v x).upper_mem, hhi rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨g.positive_mono fun x => ((gamma_bounds (v x) (s x)).mp (hs x)).1,
        g.positive_mono fun x => ((gamma_bounds (v x) (s x)).mp (hs x)).2⟩
  by_cases h : g.template = .none
  · simp only [label, eval, h, ite_true]
    simpa [HubTemplate.gamma_complement_right] using hp (!b)
  · simpa only [label, eval, h, ite_false] using hp b

end DependencyGate

/-- Appendix A.3. Choice covers all compatible input labellings, and both kinds
of template are exact on independent local completions. -/
theorem lemma_A3_hubs_and_templates {α : Type} (l : α → Label) (e : Label)
    (choices : List (Option α)) (hn : choices ≠ [])
    (q : HubTemplate) (g : DependencyGate α) (v : α → Label) (b : Bool) :
    (∀ (s : α → Bool) (d : Bool), (∀ x, inGamma (s x) (l x)) → inGamma d e →
      (∃ c, Hub.All s d c) ∧ (∀ c, Hub.All s d c → Hub.W l e c)) ∧
    (∀ c, Hub.W l e c → ∃ (s : α → Bool) (d : Bool),
      (∀ x, inGamma (s x) (l x)) ∧ inGamma d e ∧ Hub.All s d c) ∧
    (inGamma b (q.label choices v) ↔ ∃ c ∈ choices, ∃ s : α → Bool,
      (∀ x, inGamma (s x) (v x)) ∧ q.eval c s = b) ∧
    (inGamma b (g.label v) ↔ ∃ s : α → Bool,
      (∀ x, inGamma (s x) (v x)) ∧ g.eval s = b) :=
  ⟨fun s d hs hd => ⟨Hub.all_nonempty s d, fun _ => Hub.all_subset_W hs hd⟩,
    fun _ => Hub.W_achievable, q.label_exact hn v b, g.label_exact v b⟩

end Decaf

namespace Decaf

open Label

theorem HubTemplate.eval_congr_choice {α : Type} (q : HubTemplate) (c : Option α)
    {s t : α → Bool} (h : ∀ x, c = some x → s x = t x) : q.eval c s = q.eval c t := by
  cases c with
  | none => cases q <;> rfl
  | some x => cases q <;> simp [HubTemplate.eval, h x rfl]

theorem HubTemplate.label_refines {α : Type} (q : HubTemplate)
    {cs ds : List (Option α)} (hn : cs ≠ []) (hd : ds ≠ []) (hsub : ∀ c ∈ cs, c ∈ ds)
    {v v' : α → Label} (h : ∀ x, refines (v x) (v' x)) :
    refines (q.label cs v) (q.label ds v') := by
  intro b hb
  obtain ⟨c, hc, s, hs, he⟩ := (q.label_exact hn v b).mp hb
  exact (q.label_exact hd v' b).mpr ⟨c, hsub c hc, s, fun x => h x _ (hs x), he⟩

namespace DependencyGate

variable {α : Type}

private theorem tally_congr {s t : α → Bool} (xs : List (Nat × α))
    (h : ∀ x ∈ xs.map Prod.snd, s x = t x) : tally s xs = tally t xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨w, x⟩
    have hx : s x = t x := h x (by simp)
    have ht := ih fun y hy => h y (by simp [hy])
    simp [tally, hx, ht]

theorem eval_congr (g : DependencyGate α) {s t : α → Bool}
    (h : ∀ x ∈ g.inputs.map Prod.snd, s x = t x) : g.eval s = g.eval t := by
  have hs := tally_congr g.inputs h
  have hu : tally s g.unitWeights = tally t g.unitWeights := by
    apply tally_congr
    simpa [unitWeights, Function.comp_def] using h
  have hp : g.positive s = g.positive t := by cases g.template <;> simp_all [positive]
  simp [eval, hp]

theorem label_exact_on (g : DependencyGate α) (v : α → Label) (b : Bool) :
    inGamma b (g.label v) ↔ ∃ s : α → Bool,
      (∀ x ∈ g.inputs.map Prod.snd, inGamma (s x) (v x)) ∧ g.eval s = b := by
  classical
  constructor
  · intro hb
    obtain ⟨s, hs, he⟩ := (g.label_exact v b).mp hb
    exact ⟨s, fun x _ => hs x, he⟩
  · rintro ⟨s, hs, he⟩
    let t x := if x ∈ g.inputs.map Prod.snd then s x else (v x).lower
    have ht (x) : inGamma (t x) (v x) := by
      by_cases hx : x ∈ g.inputs.map Prod.snd
      · simpa only [t, hx, ite_true, ite_false] using hs x hx
      · simpa only [t, hx, ite_true, ite_false] using (v x).lower_mem
    exact (g.label_exact v b).mpr ⟨t, ht, (g.eval_congr (fun x hx => by simp only [t, hx, ite_true])).symm.trans he⟩

theorem label_refines_on (g : DependencyGate α) {v v' : α → Label}
    (h : ∀ x ∈ g.inputs.map Prod.snd, refines (v x) (v' x)) :
    refines (g.label v) (g.label v') := by
  intro b hb
  obtain ⟨s, hs, he⟩ := (g.label_exact_on v b).mp hb
  exact (g.label_exact_on v' b).mpr ⟨s, fun x hx => h x hx _ (hs x hx), he⟩

end DependencyGate
end Decaf

namespace Decaf.DependencyGate

private theorem unit_tally_le {α : Type} (v : α → Bool) (xs : List (Nat × α)) :
    tally v (xs.map fun p => (1, p.2)) ≤ xs.length := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    simp only [List.map_cons, tally, List.length_cons]
    split <;> omega

private theorem unit_tally_all {α : Type} (v : α → Bool) (xs : List (Nat × α)) :
    xs.length ≤ tally v (xs.map fun p => (1, p.2)) ↔ xs.all (fun p => v p.2) = true := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have hb := unit_tally_le v xs
    simp only [List.map_cons, tally, List.length_cons, List.all_cons, Bool.and_eq_true]
    cases h : v x.2
    · simp
      omega
    · simp [← ih]
      omega

private theorem unit_tally_any {α : Type} (v : α → Bool) (xs : List (Nat × α)) :
    1 ≤ tally v (xs.map fun p => (1, p.2)) ↔ xs.any (fun p => v p.2) = true := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    simp only [List.map_cons, tally, List.any_cons, Bool.or_eq_true]
    cases v x.2 <;> simp [ih]

theorem eval_all {α : Type} (g : DependencyGate α) (h : g.template = .all) (v : α → Bool) :
    g.eval v = g.inputs.all (fun p => v p.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eval, h, reduceCtorEq, ite_false, positive, unitWeights]
  exact (Iff.of_eq decide_eq_true_eq).trans (unit_tally_all v g.inputs)

theorem eval_any {α : Type} (g : DependencyGate α) (h : g.template = .any) (v : α → Bool) :
    g.eval v = g.inputs.any (fun p => v p.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eval, h, reduceCtorEq, ite_false, positive, unitWeights]
  exact (Iff.of_eq decide_eq_true_eq).trans (unit_tally_any v g.inputs)

theorem eval_none {α : Type} (g : DependencyGate α) (h : g.template = .none) (v : α → Bool) :
    g.eval v = !g.inputs.any (fun p => v p.2) := by
  have hh : g.positive v = g.inputs.any (fun p => v p.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [positive, h, unitWeights]
    exact (Iff.of_eq decide_eq_true_eq).trans (unit_tally_any v g.inputs)
  simp [eval, h, hh]

end Decaf.DependencyGate

