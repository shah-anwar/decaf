import Decaf.Templates

namespace Decaf

open Label

/-- An ordinary reply is directed from child to parent. A rebut adds the
opposite attack. A reliance is represented by two ordinary edges through a
vertex marked as a gate-reliance helper. -/
inductive TreeArgument where
  | ordinary | gate | gateRelianceHelper
  deriving DecidableEq, Repr

inductive TreeInput where
  | virtualAttacker | emitterHelper
  deriving DecidableEq, Repr

structure Parent {n : Nat} (v : Fin n) where
  vertex : Fin n
  earlier : vertex.val < v.val
  isMutual : Bool

/-- A topologically indexed rooted reply tree after inserting internal
gate-reliance helpers. Parent indices put the root first, regardless of the
direction in which a mutual rebut is later resolved. -/
structure ReplyTree where
  size : Nat
  nonempty : 0 < size
  parent : (v : Fin size) → Option (Parent v)
  root_only : ∀ v, parent v = none ↔ v.val = 0
  argument : Fin size → TreeArgument
  inputs : Nat
  inputTarget : Fin inputs → Fin size
  inputKind : Fin inputs → TreeInput

namespace ReplyTree

variable (T : ReplyTree)

abbrev Vertex := Fin T.size
abbrev Input := Fin T.inputs

def root : T.Vertex := ⟨0, T.nonempty⟩

/-- A true bit retains the attack from a mutual child to its parent. An
ordinary reply always attacks its parent. -/
abbrev Orientation := T.Vertex → Bool

def Attacks (a b : T.Vertex) : Prop :=
  (∃ p, T.parent a = some p ∧ p.vertex = b) ∨
  (∃ p, T.parent b = some p ∧ p.vertex = a ∧ p.isMutual = true)

def ResolvedAttacks (r : T.Orientation) (a b : T.Vertex) : Prop :=
  (∃ p, T.parent a = some p ∧ p.vertex = b ∧ (p.isMutual = false ∨ r a = true)) ∨
  (∃ p, T.parent b = some p ∧ p.vertex = a ∧ p.isMutual = true ∧ r b = false)

theorem resolved_subset {r : T.Orientation} {a b : T.Vertex} :
    T.ResolvedAttacks r a b → T.Attacks a b := by
  rintro (⟨p, hp, h, _⟩ | ⟨p, hp, h, hm, _⟩)
  · exact Or.inl ⟨p, hp, h⟩
  · exact Or.inr ⟨p, hp, h, hm⟩

theorem resolved_or_reverse (r : T.Orientation) {a b : T.Vertex} (h : T.Attacks a b) :
    T.ResolvedAttacks r a b ∨ T.ResolvedAttacks r b a := by
  rcases h with ⟨p, hp, hv⟩ | ⟨p, hp, hv, hm⟩
  · cases hm : p.isMutual with
    | false => exact Or.inl (Or.inl ⟨p, hp, hv, Or.inl hm⟩)
    | true =>
      cases hr : r a with
      | false => exact Or.inr (Or.inr ⟨p, hp, hv, hm, hr⟩)
      | true => exact Or.inl (Or.inl ⟨p, hp, hv, Or.inr hr⟩)
  · cases hr : r b with
    | false => exact Or.inl (Or.inr ⟨p, hp, hv, hm, hr⟩)
    | true => exact Or.inr (Or.inl ⟨p, hp, hv, Or.inr hr⟩)

def colour (v : T.Vertex) : Bool :=
  match T.parent v with
  | none => false
  | some p => !(colour p.vertex)
termination_by v.val
decreasing_by all_goals exact Parent.earlier _

theorem colour_parent {v : T.Vertex} {p : Parent v} (h : T.parent v = some p) :
    T.colour v = !T.colour p.vertex := by rw [colour, h]

theorem attacks_colour {a b : T.Vertex} (hab : T.Attacks a b) :
    T.colour a = !T.colour b := by
  rcases hab with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl, _⟩
  · exact T.colour_parent hp
  · simp [T.colour_parent hp]

/-- Each retained attack goes from a lower to a higher rank, so the recursion
for the resolved labelling follows only earlier attackers. -/
def rank (r : T.Orientation) (v : T.Vertex) : Nat :=
  match T.parent v with
  | none => T.size
  | some p =>
    if p.isMutual && !r v then rank r p.vertex + 1 else rank r p.vertex - 1
termination_by v.val
decreasing_by all_goals exact Parent.earlier _

theorem rank_lower (r : T.Orientation) (v : T.Vertex) :
    T.size ≤ T.rank r v + v.val := by
  rw [rank]
  split
  · omega
  · rename_i p _
    have hi := rank_lower r p.vertex
    have hp := p.earlier
    split <;> omega
termination_by v.val
decreasing_by all_goals exact Parent.earlier _

theorem rank_parent {r : T.Orientation} {v : T.Vertex} {p : Parent v}
    (h : T.parent v = some p) :
    T.rank r v = if p.isMutual && !r v then T.rank r p.vertex + 1 else T.rank r p.vertex - 1 := by
  rw [rank, h]

theorem attack_rank {r : T.Orientation} {a b : T.Vertex} (h : T.ResolvedAttacks r a b) :
    T.rank r a < T.rank r b := by
  rcases h with ⟨p, hp, rfl, hm | hr⟩ | ⟨p, hp, rfl, hm, hr⟩
  · have hl := T.rank_lower r p.vertex
    have hh := p.vertex.isLt
    rw [T.rank_parent hp]
    simp [hm]
    omega
  · have hl := T.rank_lower r p.vertex
    have hh := p.vertex.isLt
    rw [T.rank_parent hp]
    simp [hr]
    omega
  · rw [T.rank_parent hp]
    simp [hm, hr]

/-- Reinstatement on a two-valued attack graph, with explicitly valued external attackers. -/
def BinaryLabelling (attack : T.Vertex → T.Vertex → Prop)
    (i : T.Input → Bool) (l : T.Vertex → Bool) : Prop :=
  ∀ x, l x = true ↔ (∀ y, attack y x → l y = false) ∧
    (∀ p, T.inputTarget p = x → i p = false)

noncomputable def resolvedTree (r : T.Orientation) (i : T.Input → Bool) (x : T.Vertex) : Bool :=
  @decide ((∀ y : {y // T.ResolvedAttacks r y x}, resolvedTree r i y.val = false) ∧
    (∀ p, T.inputTarget p = x → i p = false)) (Classical.propDecidable _)
termination_by T.rank r x
decreasing_by exact T.attack_rank y.property

theorem resolved_labelling (r : T.Orientation) (i : T.Input → Bool) :
    T.BinaryLabelling (T.ResolvedAttacks r) i (T.resolvedTree r i) := by
  intro x
  rw [resolvedTree, @decide_eq_true_eq _ (Classical.propDecidable _)]
  exact ⟨fun ⟨ha, hi⟩ => ⟨fun y hy => ha ⟨y, hy⟩, hi⟩,
    fun ⟨ha, hi⟩ => ⟨fun y => ha y.val y.property, hi⟩⟩

theorem labelling_unique {r : T.Orientation} {i : T.Input → Bool} {l : T.Vertex → Bool}
    (h : T.BinaryLabelling (T.ResolvedAttacks r) i l) (x : T.Vertex) :
    T.resolvedTree r i x = l x := by
  apply Bool.eq_iff_iff.mpr
  rw [T.resolved_labelling r i x, h x]
  constructor <;> rintro ⟨ha, hi⟩ <;> refine ⟨?_, hi⟩
  · intro y hy
    exact (labelling_unique h y).symm.trans (ha y hy)
  · intro y hy
    exact (labelling_unique h y).trans (ha y hy)
termination_by T.rank r x
decreasing_by all_goals exact T.attack_rank hy

theorem resolved_original_labelling (r : T.Orientation) (i : T.Input → Bool) :
    T.BinaryLabelling T.Attacks i (T.resolvedTree r i) := by
  intro x
  constructor
  · intro hx
    have ⟨ha, hi⟩ := (T.resolved_labelling r i x).mp hx
    refine ⟨?_, hi⟩
    intro y hy
    rcases T.resolved_or_reverse r hy with hr | hr
    · exact ha y hr
    · apply Bool.eq_false_iff.mpr
      intro h
      have h' := ((T.resolved_labelling r i y).mp h).1 x hr
      simp_all
  · rintro ⟨ha, hi⟩
    exact (T.resolved_labelling r i x).mpr ⟨fun y hy => ha y (T.resolved_subset hy), hi⟩

/-- Finite grounded derivations. An IN derivation defeats every attacker;
an OUT derivation uses one already established IN attacker. -/
inductive Grounded (i : T.Input → Label) : Bool → T.Vertex → Prop where
  | accept {x} : (∀ y, T.Attacks y x → Grounded i false y) →
      (∀ p, T.inputTarget p = x → i p = .out) → Grounded i true x
  | reject {x y} : T.Attacks y x → Grounded i true y → Grounded i false x
  | external {x p} : T.inputTarget p = x → i p = .in_ → Grounded i false x

theorem grounded_sound {i : T.Input → Label} {j : T.Input → Bool} {l : T.Vertex → Bool}
    (hj : ∀ p, inGamma (j p) (i p)) (hl : T.BinaryLabelling T.Attacks j l)
    {b : Bool} {x : T.Vertex} (h : T.Grounded i b x) : l x = b := by
  induction h with
  | accept _ hi ih =>
    exact (hl _).mpr ⟨ih, fun p hp => by simpa [hi p hp, inGamma] using hj p⟩
  | reject ha _ ih =>
    exact Bool.eq_false_iff.mpr fun hx =>
      Bool.noConfusion ((((hl _).mp hx).1 _ ha).symm.trans ih)
  | external hp hv =>
    exact Bool.eq_false_iff.mpr fun hx =>
      Bool.noConfusion ((((hl _).mp hx).2 _ hp).symm.trans (hv ▸ hj _))

theorem grounded_incompatible {i : T.Input → Label} {x : T.Vertex}
    (ht : T.Grounded i true x) (hf : T.Grounded i false x) : False := by
  have h := T.resolved_original_labelling (fun _ => false) (fun p => (i p).lower)
  have hj := fun p => (i p).lower_mem
  exact Bool.noConfusion ((T.grounded_sound hj h hf).symm.trans (T.grounded_sound hj h ht))

noncomputable def groundedTree (i : T.Input → Label) (x : T.Vertex) : Label :=
  @ite _ (T.Grounded i true x) (Classical.propDecidable _) .in_
    (@ite _ (T.Grounded i false x) (Classical.propDecidable _) .out .undec)

theorem grounded_accepted {i : T.Input → Label} {x : T.Vertex} :
    T.groundedTree i x = .in_ ↔ T.Grounded i true x := by
  classical
  by_cases ht : T.Grounded i true x <;> by_cases hf : T.Grounded i false x <;>
    simp [groundedTree, ht, hf]

theorem grounded_rejected {i : T.Input → Label} {x : T.Vertex} :
    T.groundedTree i x = .out ↔ T.Grounded i false x := by
  classical
  by_cases ht : T.Grounded i true x
  · simpa [groundedTree, ht] using fun hf => T.grounded_incompatible ht hf
  · simp [groundedTree, ht]

theorem grounded_in_rule {i : T.Input → Label} {x : T.Vertex} :
    T.groundedTree i x = .in_ ↔
      (∀ y, T.Attacks y x → T.groundedTree i y = .out) ∧
      (∀ p, T.inputTarget p = x → i p = .out) := by
  rw [T.grounded_accepted]
  simp only [T.grounded_rejected]
  constructor
  · intro h
    cases h with
    | accept ha hi => exact ⟨ha, hi⟩
  · rintro ⟨ha, hi⟩
    exact .accept ha hi

theorem grounded_out_rule {i : T.Input → Label} {x : T.Vertex} :
    T.groundedTree i x = .out ↔
      (∃ y, T.Attacks y x ∧ T.groundedTree i y = .in_) ∨
      (∃ p, T.inputTarget p = x ∧ i p = .in_) := by
  rw [T.grounded_rejected]
  simp only [T.grounded_accepted]
  constructor
  · intro h
    cases h with
    | reject ha hin => exact Or.inl ⟨_, ha, hin⟩
    | external hp hin => exact Or.inr ⟨_, hp, hin⟩
  · rintro (⟨_, ha, hin⟩ | ⟨_, hp, hin⟩)
    · exact .reject ha hin
    · exact .external hp hin

theorem binary_refines_grounded {i : T.Input → Label} {j : T.Input → Bool}
    {l : T.Vertex → Bool} (hj : ∀ p, inGamma (j p) (i p))
    (hl : T.BinaryLabelling T.Attacks j l) (x : T.Vertex) :
    inGamma (l x) (T.groundedTree i x) := by
  generalize heq : T.groundedTree i x = s
  cases s with
  | in_ => exact T.grounded_sound hj hl (T.grounded_accepted.mp heq)
  | out => exact T.grounded_sound hj hl (T.grounded_rejected.mp heq)
  | undec => trivial

theorem orient_labelling {i : T.Input → Bool} {l : T.Vertex → Bool}
    (hl : T.BinaryLabelling T.Attacks i l) :
    ∃ r, ∀ x, T.resolvedTree r i x = l x := by
  let r (x : T.Vertex) := l x
  refine ⟨r, T.labelling_unique ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨fun y hy => ((hl x).mp hx).1 y (T.resolved_subset hy), ((hl x).mp hx).2⟩
  · rintro ⟨ha, hi⟩
    apply (hl x).mpr
    refine ⟨?_, hi⟩
    intro y hy
    apply Bool.eq_false_iff.mpr
    intro hyin
    have hxout : l x = false := by
      apply Bool.eq_false_iff.mpr
      intro hx
      exact Bool.noConfusion ((((hl x).mp hx).1 y hy).symm.trans hyin)
    have hr : T.ResolvedAttacks r y x := by
      rcases hy with ⟨p, hp, hv⟩ | ⟨p, hp, hv, hm⟩
      · exact Or.inl ⟨p, hp, hv, Or.inr hyin⟩
      · exact Or.inr ⟨p, hp, hv, hm, hxout⟩
    exact Bool.noConfusion ((ha y hr).symm.trans hyin)

/-- A bipartite completion preserves decided labels, accepting undecided
arguments of one colour and rejecting undecided arguments of the other. -/
def completeColour (c : Bool) (k : Bool) (l : Label) : Bool :=
  match l with
  | .in_ => true
  | .out => false
  | .undec => c == k

theorem completeColour_gamma (c k : Bool) (l : Label) :
    inGamma (completeColour c k l) l := by cases l <;> simp [completeColour, inGamma]

theorem not_colour_eq_false {a b c : Bool} (h : a = !b) (ha : (c == b) = true) :
    (c == a) = false := by cases a <;> cases b <;> cases c <;> simp_all

theorem not_colour_eq_true {a b c : Bool} (h : a = !b) (ha : (c == b) = false) :
    (c == a) = true := by cases a <;> cases b <;> cases c <;> simp_all

theorem colour_labelling (i : T.Input → Label) (c : Bool) :
    T.BinaryLabelling T.Attacks
      (fun p => completeColour c (!T.colour (T.inputTarget p)) (i p))
      (fun x => completeColour c (T.colour x) (T.groundedTree i x)) := by
  classical
  intro x
  change completeColour c (T.colour x) (T.groundedTree i x) = true ↔
    (∀ y, T.Attacks y x → completeColour c (T.colour y) (T.groundedTree i y) = false) ∧
    (∀ p, T.inputTarget p = x → completeColour c (!T.colour (T.inputTarget p)) (i p) = false)
  generalize hg : T.groundedTree i x = l
  cases l with
  | in_ =>
    obtain ⟨ha, hi⟩ := T.grounded_in_rule.mp hg
    exact ⟨fun _ => ⟨fun y hy => by rw [ha y hy]; rfl,
      fun p hp => by rw [hi p hp]; rfl⟩, fun _ => rfl⟩
  | out =>
    rcases T.grounded_out_rule.mp hg with ⟨y, ha, hy⟩ | ⟨p, hp, h⟩
    · simp only [completeColour, Bool.false_eq_true, false_iff, not_and]
      intro h _
      have := h y ha
      simp [hy] at this
    · simp only [completeColour, Bool.false_eq_true, false_iff, not_and]
      intro _ hh
      have := hh p hp
      simp [h] at this
  | undec =>
    constructor
    · intro hc
      have hp (y : T.Vertex) (h : T.Attacks y x) :
          completeColour c (T.colour y) (T.groundedTree i y) = false := by
        generalize hh : T.groundedTree i y = sy
        cases sy with
        | in_ => have := T.grounded_out_rule.mpr (Or.inl ⟨y, h, hh⟩); simp_all
        | out => rfl
        | undec =>
          exact not_colour_eq_false (T.attacks_colour h) hc
      refine ⟨hp, ?_⟩
      intro p h
      rw [h]
      generalize hh : i p = sp
      cases sp with
      | in_ => have := T.grounded_out_rule.mpr (Or.inr ⟨p, h, hh⟩); simp_all
      | out => rfl
      | undec => exact not_colour_eq_false rfl hc
    · rintro ⟨ha, hi⟩
      apply Bool.eq_true_of_ne_false
      intro h
      have hnot : ¬T.groundedTree i x = .in_ := by simp [hg]
      have hex : (∃ y, T.Attacks y x ∧ T.groundedTree i y ≠ .out) ∨
          (∃ p, T.inputTarget p = x ∧ i p ≠ .out) := by
        apply Classical.byContradiction
        intro hh
        apply hnot
        apply T.grounded_in_rule.mpr
        exact ⟨fun y hy => Classical.byContradiction fun hn => hh (Or.inl ⟨y, hy, hn⟩),
          fun p hp => Classical.byContradiction fun hn => hh (Or.inr ⟨p, hp, hn⟩)⟩
      rcases hex with ⟨y, hy, hs⟩ | ⟨p, hp, hs⟩
      · have hh : T.groundedTree i y = .undec := by
          cases hly : T.groundedTree i y with
          | in_ => have := T.grounded_out_rule.mpr (Or.inl ⟨y, hy, hly⟩); simp_all
          | out => contradiction
          | undec => rfl
        have h' := ha y hy
        rw [hh] at h'
        exact Bool.noConfusion (h'.symm.trans
          (not_colour_eq_true (T.attacks_colour hy) h))
      · have hh : i p = .undec := by
          cases hpi : i p with
          | in_ => have := T.grounded_out_rule.mpr (Or.inr ⟨p, hp, hpi⟩); simp_all
          | out => contradiction
          | undec => rfl
        have h' := hi p hp
        rw [hp, hh] at h'
        exact Bool.noConfusion (h'.symm.trans
          (not_colour_eq_true rfl h))

end ReplyTree

/-- Appendix A.2, pointwise equality of grounded possibilities and the
Boolean values realized by independent inputs and strict resolutions. -/
theorem lemma_A2_trees (T : ReplyTree) (i : T.Input → Label) (x : T.Vertex) (b : Bool) :
    inGamma b (T.groundedTree i x) ↔
      ∃ (j : T.Input → Bool) (r : T.Orientation), (∀ p, inGamma (j p) (i p)) ∧
        T.resolvedTree r j x = b := by
  constructor
  · intro hb
    let c := if b then T.colour x else !T.colour x
    let j p := ReplyTree.completeColour c (!T.colour (T.inputTarget p)) (i p)
    obtain ⟨r, hr⟩ := T.orient_labelling (T.colour_labelling i c)
    refine ⟨j, r, fun p => ReplyTree.completeColour_gamma _ _ (i p), ?_⟩
    rw [hr x]
    generalize he : T.groundedTree i x = s at hb ⊢
    cases s with
    | in_ => exact hb.symm
    | out => exact hb.symm
    | undec => dsimp [c]
               cases b <;> cases T.colour x <;> rfl
  · rintro ⟨j, r, hj, rfl⟩
    exact T.binary_refines_grounded hj (T.resolved_original_labelling r j) x

end Decaf

namespace Decaf.ReplyTree

variable (T : ReplyTree)

/-- The highest vertex of the undirected component of mutual edges. -/
def clusterRoot (v : T.Vertex) : T.Vertex :=
  match T.parent v with
  | none => v
  | some p => if p.isMutual then clusterRoot p.vertex else v
termination_by v.val
decreasing_by exact p.earlier

theorem clusterRoot_le (v : T.Vertex) : (T.clusterRoot v).val ≤ v.val := by
  rw [clusterRoot.eq_def]
  split
  · exact Nat.le_refl _
  · rename_i p hp
    split
    · exact Nat.le_trans (clusterRoot_le p.vertex) (Nat.le_of_lt p.earlier)
    · exact Nat.le_refl _
termination_by v.val
decreasing_by exact Parent.earlier _

theorem clusterRoot_mutual {v : T.Vertex} {p : Parent v}
    (hp : T.parent v = some p) (hm : p.isMutual = true) :
    T.clusterRoot v = T.clusterRoot p.vertex := by
  rw [clusterRoot.eq_def T v, hp]
  simp [hm]

theorem clusterRoot_directed {v : T.Vertex} {p : Parent v}
    (hp : T.parent v = some p) (hm : p.isMutual = false) :
    T.clusterRoot v = v := by
  rw [clusterRoot.eq_def T v, hp]
  simp [hm]

theorem clusterRoot_root : T.clusterRoot T.root = T.root := by
  rw [clusterRoot.eq_def T T.root, (T.root_only T.root).mpr rfl]

theorem attacks_irrefl (v : T.Vertex) : ¬ T.Attacks v v := by
  rintro (⟨p, _, hp⟩ | ⟨p, _, hp, _⟩) <;>
    have h := p.earlier <;> rw [hp] at h <;> omega

/-- The root can attack another tree vertex only through a real mutual
rebut. This fact also applies when that root becomes a clique option. -/
theorem root_attacks_mutual {x : T.Vertex} (h : T.Attacks T.root x) : T.Attacks x T.root := by
  rcases h with ⟨p, hp, _⟩ | ⟨p, hp, he, _⟩
  · rw [(T.root_only T.root).mpr rfl] at hp
    cases hp
  · exact Or.inl ⟨p, hp, he⟩

end Decaf.ReplyTree

namespace Decaf.ReplyTree

variable (T : ReplyTree)

/-- A fixed extra attacker at the root represents the effect of an accepted
rival in the clique. The existing attacks and mutual pairs stay intact. -/
def withRootBlock : ReplyTree where
  size := T.size
  nonempty := T.nonempty
  parent := T.parent
  root_only := T.root_only
  argument := T.argument
  inputs := T.inputs + 1
  inputTarget := Fin.lastCases T.root T.inputTarget
  inputKind := Fin.lastCases .virtualAttacker T.inputKind

def blockInputs (b : Bool) (j : T.Input → Bool) : T.withRootBlock.Input → Bool :=
  Fin.lastCases b j

theorem rootBlock_binary {b : Bool} {j : T.Input → Bool} {l : T.Vertex → Bool} :
    T.withRootBlock.BinaryLabelling T.Attacks (T.blockInputs b j) l ↔
      ∀ x, l x = true ↔ (∀ y, T.Attacks y x → l y = false) ∧
        (∀ p, T.inputTarget p = x → j p = false) ∧ (x = T.root → b = false) := by
  have ports (x : T.Vertex) :
      (∀ p, T.withRootBlock.inputTarget p = x → T.blockInputs b j p = false) ↔
        (∀ p, T.inputTarget p = x → j p = false) ∧ (x = T.root → b = false) := by
    constructor
    · intro h
      refine ⟨fun p => ?_, fun he => ?_⟩
      · simpa only [withRootBlock, blockInputs, Fin.lastCases_castSucc] using h p.castSucc
      · have hh := h (Fin.last T.inputs)
        simp only [withRootBlock, blockInputs, Fin.lastCases_last] at hh
        exact hh he.symm
    · rintro ⟨hi, hr⟩ p
      refine Fin.lastCases ?_ (fun q => ?_) p
      · simpa only [withRootBlock, blockInputs, Fin.lastCases_last] using
          (fun he : T.root = x => hr he.symm)
      · simpa only [withRootBlock, blockInputs, Fin.lastCases_castSucc] using hi q
  constructor
  · intro h x
    exact (h x).trans (and_congr_right (fun _ => ports x))
  · intro h x
    exact (h x).trans (and_congr_right (fun _ => (ports x).symm))

end Decaf.ReplyTree

namespace Decaf.ReplyTree

open Label

variable (T : ReplyTree)

/-- Three-valued reinstatement with fixed external input labels. -/
def Complete (i : T.Input → Label) (l : T.Vertex → Label) : Prop :=
  ∀ x, (l x = .in_ ↔ (∀ y, T.Attacks y x → l y = .out) ∧
      (∀ p, T.inputTarget p = x → i p = .out)) ∧
    (l x = .out ↔ (∃ y, T.Attacks y x ∧ l y = .in_) ∨
      (∃ p, T.inputTarget p = x ∧ i p = .in_))

theorem grounded_complete (i : T.Input → Label) : T.Complete i (T.groundedTree i) :=
  fun _ => ⟨T.grounded_in_rule, T.grounded_out_rule⟩

theorem complete_respects_derivation {i : T.Input → Label} {l : T.Vertex → Label}
    (hl : T.Complete i l) {b : Bool} {x : T.Vertex} (h : T.Grounded i b x) :
    l x = ofBool b := by
  induction h with
  | accept _ hi ih => exact (hl _).1.mpr ⟨ih, hi⟩
  | reject ha _ ih => exact (hl _).2.mpr (Or.inl ⟨_, ha, ih⟩)
  | external ha hi => exact (hl _).2.mpr (Or.inr ⟨_, ha, hi⟩)

/-- The grounded labelling is the least informative complete labelling. -/
theorem grounded_least {i : T.Input → Label} {l : T.Vertex → Label} (hl : T.Complete i l)
    (x : T.Vertex) : refines (l x) (T.groundedTree i x) := by
  generalize he : T.groundedTree i x = g
  cases g with
  | undec => exact refines_undec _
  | in_ =>
    have h := T.complete_respects_derivation hl (T.grounded_accepted.mp he)
    rw [h]
    exact refines_refl .in_
  | out =>
    have h := T.complete_respects_derivation hl (T.grounded_rejected.mp he)
    rw [h]
    exact refines_refl .out

end Decaf.ReplyTree

