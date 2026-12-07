import Decaf.Exactness
import Decaf.Dung

namespace Decaf

open Label

namespace Clique

/-- Distinct names for original arguments, emitted values, and the two
members of each undefined-annotation rebut. -/
inductive Atom (n : Nat) where
  | argument (tree : Fin n) (index : Nat)
  | emitter (hub : Fin n)
  | undefined (tree : Fin n) (port option : Nat) (opposite : Bool)
  deriving DecidableEq, Repr

inductive Expression (n : Nat) where
  | atom (a : Atom n)
  | nor (tag : Nat) (inputs : List (Expression n))
  deriving Repr

inductive Site (n : Nat) where
  | emitter (hub : Fin n)
  | feed (tree : Fin n) (port : Nat)
  deriving DecidableEq, Repr

inductive Address (n : Nat) where
  | atom (a : Atom n)
  | auxiliary (site : Site n) (tag : Nat) (inputs : List (Expression n))
  deriving Repr

variable {n : Nat}

def Expression.output (site : Site n) : Expression n → Address n
  | .atom a => .atom a
  | .nor tag xs => .auxiliary site tag xs

def Expression.nodes (site : Site n) (expr : Expression n) : List (Address n) :=
  expr.output site :: match expr with
  | .atom _ => []
  | .nor _ xs => xs.attach.flatMap fun child => child.val.nodes site
termination_by sizeOf expr
decreasing_by
  have h := List.sizeOf_lt_of_mem child.property
  simp_wf
  omega

theorem Expression.output_mem (site : Site n) (e : Expression n) :
    e.output site ∈ e.nodes site := by rw [nodes.eq_def]; exact List.mem_cons_self

theorem Expression.children_mem (site : Site n) {tag : Nat} {xs : List (Expression n)}
    {a : Address n} {x : Expression n} (hx : x ∈ xs) (ha : a ∈ x.nodes site) :
    a ∈ (Expression.nor tag xs).nodes site := by
  rw [nodes]
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, ha⟩


def nonePositive (F : Framework n) (h : Fin n) : Expression n :=
  .nor 0 (match F.node h with
    | .tree _ => []
    | .hub hub =>
      ((List.finRange (F.arity h)).filter hub.positive).map fun x =>
        .atom (.argument (hub.options x).val 0))

def optionValue (F : Framework n) {v : Fin n} (p : Nat) (s : Prior v)
    (rs : List (Prior v)) (x : Fin (F.arity s.val)) : Annotation rs.length → Expression n
  | .constant _ => .atom (.undefined v p x.val false)
  | .undefined => .atom (.undefined v p x.val false)
  | .emitter j => .atom (.emitter (rs.get j).val)

def goodOptions (F : Framework n) {v : Fin n} (p : Nat) (q : HubTemplate) (s : Prior v)
    (rs : List (Prior v)) (beta : Fin (F.arity s.val) → Annotation rs.length) :
    List (Expression n) :=
  match F.node s.val with
  | .tree _ => []
  | .hub hub =>
    (List.finRange (F.arity s.val)).filterMap fun x =>
      let option := Expression.atom (Atom.argument (hub.options x).val 0)
      if q = .presence ∨ q = .absence then some option else
        match beta x with
        | .constant true => some option
        | .constant false => none
        | annotation => some (.nor (3 * x.val + 2)
            [.nor (3 * x.val) [option],
              .nor (3 * x.val + 1) [optionValue F p s rs x annotation]])

/-- The gate's virtual attack is flattened into precisely the input
attacks of the NOR at the gate. In particular a dependency NONE uses
the emitter attacks directly, and ALL uses one negation per emitter. -/
def feedExpressions (F : Framework n) {v : Fin n} (p : Nat) :
    Feed F.arity v → List (Expression n)
  | .emitter s => [.nor 0 [.atom (.emitter s.val)]]
  | .hubGate q s rs beta =>
    let noGood := Expression.nor (3 * F.arity s.val) (goodOptions F p q s rs beta)
    match q with
    | .all | .presence => [noGood]
    | .absence | .absenceV => [.nor (3 * F.arity s.val + 1) [noGood]]
  | .dependencyGate gate =>
    let emits := gate.inputs.map (fun x => Expression.atom (Atom.emitter x.2.val))
    match gate.template with
    | .all => emits.zipIdx.map fun (e, i) => .nor i [e]
    | .any => [.nor 0 emits]
    | .none => emits
    | .atLeast _ | .wsum _ => []

/-- Remark 2 covers the three Boolean dependency templates. -/
def BooleanGates (F : Framework n) : Prop :=
  ∀ (v : Fin n) (t : TreeNode F.arity v), F.node v = .tree t →
    ∀ p g, t.feed p = .dependencyGate g →
      g.template = .all ∨ g.template = .any ∨ g.template = .none

/-- An exhaustiveness argument has no original or flattened attacker.
An emitter reliance into it would act as an attacker in the encoding. -/
def UnattackedExhaustiveness (F : Framework n) : Prop :=
  ∀ (h : Fin n) (hub : HubNode F.arity h), F.node h = .hub hub →
    ∀ s, hub.exhaustive = some s →
      ∀ t : TreeNode F.arity s.val, F.node s.val = .tree t →
        (∀ a, ¬ t.tree.Attacks a t.tree.root) ∧
        (∀ p, t.tree.inputTarget p ≠ t.tree.root)

def argumentAddresses (F : Framework n) (v : Fin n) : List (Address n) :=
  match F.node v with
  | .hub _ => []
  | .tree t => (List.finRange t.tree.size).map (fun x => .atom (.argument v x.val))

def treeExpressions (F : Framework n) (v : Fin n) :
    List (Site n × Expression n) :=
  match F.node v with
  | .hub _ => []
  | .tree t => (List.finRange t.tree.inputs).flatMap fun p =>
    (feedExpressions F p.val (t.feed p)).map fun e => (.feed v p.val, e)

def emitterExpressions (F : Framework n) (v : Fin n) : List (Site n × Expression n) :=
  if (F.node v).isDependencyHub then [(.emitter v, nonePositive F v)] else []

private def extra (a : Address n) : List (Address n) :=
  match a with
  | .atom (.undefined v p x b) => [.atom (.undefined v p x (!b))]
  | _ => []

def vertices (F : Framework n) : List (Address n) :=
  let args := (List.finRange n).flatMap (argumentAddresses F)
  let aux := (List.finRange n).flatMap fun v =>
    (treeExpressions F v ++ emitterExpressions F v).flatMap fun (site, expr) => expr.nodes site
  let emits := ((List.finRange n).filter (fun v => (F.node v).isDependencyHub)).map
    (fun v => Address.atom (.emitter v))
  args ++ aux ++ aux.flatMap extra ++ emits

abbrev Vertex (F : Framework n) := {a : Address n // a ∈ vertices F}

theorem argument_mem {F : Framework n} {v : Fin n} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) (x : t.tree.Vertex) :
    Address.atom (.argument v x.val) ∈ vertices F := by
  simp only [vertices, List.mem_append]
  apply Or.inl
  apply Or.inl
  apply Or.inl
  exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by
    simp only [argumentAddresses, hv]
    exact List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩⟩

def original (F : Framework n) (u : F.Argument) : Vertex F :=
  ⟨.atom (.argument u.vertex u.index.val), argument_mem u.inTree u.index⟩

def OptionOf (F : Framework n) (v : Fin n) (h : Fin n) (x : Fin (F.arity h)) : Prop :=
  ∃ hub : HubNode F.arity h, F.node h = .hub hub ∧ (hub.options x).val = v

def CliqueAttack (F : Framework n) (a b : Fin n) : Prop :=
  ∃ (h : Fin n) (x y : Fin (F.arity h)), x ≠ y ∧ OptionOf F a h x ∧ OptionOf F b h y

def OriginalAttack (F : Framework n) (a b : Address n) : Prop :=
  ∃ (v : Fin n) (t : TreeNode F.arity v) (x y : t.tree.Vertex),
    F.node v = .tree t ∧ a = .atom (.argument v x.val) ∧ b = .atom (.argument v y.val) ∧
      t.tree.Attacks x y

def FeedAttack (F : Framework n) (a b : Address n) : Prop :=
  ∃ (v : Fin n) (t : TreeNode F.arity v) (p : t.tree.Input) (e : Expression n),
    F.node v = .tree t ∧ e ∈ feedExpressions F p.val (t.feed p) ∧
      a = e.output (.feed v p.val) ∧ b = .atom (.argument v (t.tree.inputTarget p).val)

def Attacks (F : Framework n) (a b : Address n) : Prop :=
  match b with
  | .auxiliary site _ es => ∃ e ∈ es, a = e.output site
  | .atom (.emitter h) => a = (nonePositive F h).output (.emitter h)
  | .atom (.undefined v p x rev) => a = .atom (.undefined v p x (!rev))
  | .atom (.argument v idx) =>
    OriginalAttack F a b ∨ FeedAttack F a b ∨
      (idx = 0 ∧ ∃ u, a = .atom (.argument u 0) ∧ CliqueAttack F u v)

end Clique

/-- Pure-Dung flattening of the Boolean fragment. Arguments retain their
ordinary attacks; auxiliary vertices are ordinary Dung arguments. -/
noncomputable def cliqueEncode {n : Nat} (F : Framework n) : DungAF (Clique.Vertex F) where
  vertices := (Clique.vertices F).attach
  covers := List.mem_attach _
  att a b := Clique.Attacks F a.val b.val
  decidableAtt _ _ := Classical.propDecidable _

end Decaf

namespace Decaf

namespace Clique

variable {n : Nat} {F : Framework n}

theorem treeExpression_mem {v : Fin n} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) (p : t.tree.Input) {e : Expression n}
    (he : e ∈ feedExpressions F p.val (t.feed p)) :
    (.feed v p.val, e) ∈ treeExpressions F v := by
  simp only [treeExpressions, hv]
  exact List.mem_flatMap.mpr ⟨p, List.mem_finRange p, List.mem_map.mpr ⟨e, he, rfl⟩⟩

theorem expression_mem {v : Fin n} {site : Site n} {e : Expression n}
    (he : (site, e) ∈ treeExpressions F v ++ emitterExpressions F v)
    {a : Address n} (ha : a ∈ e.nodes site) : a ∈ vertices F := by
  simp only [vertices, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
    List.mem_flatMap.mpr ⟨(site, e), he, ha⟩⟩)))

theorem emitter_aux_mem {v : Fin n} (hv : (F.node v).isDependencyHub = true) :
    (nonePositive F v).output (.emitter v) ∈ vertices F := by
  apply expression_mem (v := v) (site := .emitter v) (e := nonePositive F v)
  · simp [emitterExpressions, hv]
  · exact (nonePositive F v).output_mem _

theorem undefined_opposite_mem {v : Fin n} {p x : Nat} {b : Bool}
    (h : Address.atom (.undefined v p x b) ∈ vertices F) :
    Address.atom (.undefined v p x (!b)) ∈ vertices F := by
  unfold vertices at h ⊢
  simp only [List.mem_append] at h ⊢
  rcases h with ((ha | he) | he) | he
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp ha
    cases hv : F.node a <;> simp [argumentAddresses, hv] at ha
  · exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨_, he, by simp [extra]⟩))
  · obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
    cases a with
    | auxiliary => simp [extra] at he
    | atom a =>
      cases a with
      | argument => simp [extra] at he
      | emitter => simp [extra] at he
      | undefined w q y c =>
        have hh : Address.atom (.undefined v p x b) = .atom (.undefined w q y (!c)) :=
          List.mem_singleton.mp he
        cases hh
        exact Or.inl (Or.inl (Or.inr (by simpa using ha)))
  · simp at he

/-- Reinstatement on the finite encoding, written on raw names. Values on
names outside the finite vertex list are irrelevant. -/
def Reinstates (F : Framework n) (l : Address n → Bool) : Prop :=
  ∀ x ∈ vertices F, l x = true ↔ ∀ y ∈ vertices F, Attacks F y x → l y = false

theorem raw_reinstates_of_stable (l : Address n → Bool)
    (h : (cliqueEncode F).Stable (fun x => l x.val = true)) : Reinstates F l := by
  have h' := ((cliqueEncode F).reinstates_iff_stable (fun x => l x.val)).mpr h
  intro x hx
  constructor
  · exact fun h y hy ha => (h' ⟨x, hx⟩).mp h ⟨y, hy⟩ ha
  · exact fun h => (h' ⟨x, hx⟩).mpr (fun y ha => h y.val y.property ha)

theorem stable_of_raw_reinstates {l : Address n → Bool} (h : Reinstates F l) :
    (cliqueEncode F).Stable (fun x => l x.val = true) := by
  apply ((cliqueEncode F).reinstates_iff_stable _).mp
  intro x
  constructor
  · exact fun he y ha => (h x.val x.property).mp he y.val y.property ha
  · exact fun he => (h x.val x.property).mpr (fun y hy ha => he ⟨y, hy⟩ ha)

def Expression.eval (l : Atom n → Bool) (e : Expression n) : Bool :=
  match e with
  | .atom a => l a
  | .nor _ es => !(es.attach.any fun d => d.val.eval l)
termination_by sizeOf e
decreasing_by
  have h := List.sizeOf_lt_of_mem d.property
  simp_wf
  omega

@[simp] theorem Expression.eval_atom (l : Atom n → Bool) (a : Atom n) :
    (Expression.atom a).eval l = l a := by rw [eval]

theorem Expression.eval_nor (l : Atom n → Bool) (tag : Nat) (es : List (Expression n)) :
    (Expression.nor tag es).eval l = !(es.any fun d => d.eval l) := by
  rw [eval]
  simp

theorem eval_nor_iff {l : Atom n → Bool} {tag : Nat} {es : List (Expression n)} :
    (Expression.nor tag es).eval l = true ↔ ∀ e ∈ es, e.eval l = false := by
  rw [Expression.eval_nor]
  simp

theorem Reinstates.eval_eq {l : Address n → Bool} (h : Reinstates F l) (site : Site n)
    (e : Expression n) (he : ∀ a ∈ e.nodes site, a ∈ vertices F) :
    l (e.output site) = e.eval (fun a => l (.atom a)) :=
  match e with
  | .atom _ => by simp [Expression.output]
  | .nor tag es => by
    apply Bool.eq_iff_iff.mpr
    rw [h _ (he _ (Expression.output_mem _ _)), eval_nor_iff]
    constructor
    · intro hh a ha
      have hv (u) (hu : u ∈ a.nodes site) := he u (Expression.children_mem site ha hu)
      have hfa := hh _ (hv _ (Expression.output_mem _ _)) ⟨a, ha, rfl⟩
      exact (Reinstates.eval_eq h site a hv).symm.trans hfa
    · intro hh b _ hb
      obtain ⟨a, ha, rfl⟩ := hb
      have hv (u) (hu : u ∈ a.nodes site) := he u (Expression.children_mem site ha hu)
      exact (Reinstates.eval_eq h site a hv).trans (hh a ha)
termination_by sizeOf e
decreasing_by all_goals
  have hh := List.sizeOf_lt_of_mem ha
  simp_wf
  omega

/-- An option's membership wire is indexed by its position in the hub. -/
def optionWire {h : Fin n} {hub : HubNode F.arity h} (hh : F.node h = .hub hub)
    (x : Fin (F.arity h)) : F.Wire :=
  ⟨h, ⟨x.val, by
    simp only [Framework.incoming, hh, Node.incoming, List.length_append, List.length_map,
      List.length_finRange]
    have := x.isLt
    omega⟩⟩

theorem optionWire_source {h : Fin n} {hub : HubNode F.arity h} (hh : F.node h = .hub hub)
    (x : Fin (F.arity h)) : (optionWire hh x).source = (hub.options x).val := by
  have hi : x.val < (F.incoming h).length := (optionWire hh x).index.isLt
  change ((F.incoming h)[x.val]'hi).val = _
  simp only [Framework.incoming, hh, Node.incoming, List.getElem_append_left
    (show x.val < (List.map hub.options (List.finRange (F.arity h))).length by
      simp), List.getElem_map, List.getElem_finRange]
  rfl

theorem option_tree (hF : WellFormed F) {v h : Fin n} {x : Fin (F.arity h)}
    (hx : OptionOf F v h x) : F.isHub v = false := by
  obtain ⟨hub, hh, he⟩ := hx
  have hHub : F.isHub h = true := by simp [Framework.isHub, hh, Node.isHub]
  rw [← he]
  exact F.incoming_tree hF hHub (F.option_incoming hh x)

theorem option_unique (hF : WellFormed F) {v h j : Fin n}
    {x : Fin (F.arity h)} {y : Fin (F.arity j)}
    (hx : OptionOf F v h x) (hy : OptionOf F v j y) :
    ∃ he : h = j, (he ▸ x) = y := by
  have htree := option_tree hF hx
  obtain ⟨hub, hh, hv⟩ := hx
  obtain ⟨hub', hj, hv'⟩ := hy
  have he := F.wire_unique_from_tree hF htree
    ((optionWire_source hh x).trans hv) ((optionWire_source hj y).trans hv')
  have howner : h = j := congrArg Framework.Wire.head he
  subst j
  refine ⟨rfl, Fin.ext ?_⟩
  exact congrArg (fun e : F.Wire => e.index.val) he

theorem clique_irrefl (hF : WellFormed F) (v : Fin n) : ¬ CliqueAttack F v v := by
  rintro ⟨h, x, y, hn, hx, hy⟩
  obtain ⟨he, hxy⟩ := option_unique hF hx hy
  have her : he = rfl := Subsingleton.elim _ _
  cases her
  exact hn hxy

theorem clique_symmetric {a b : Fin n} : CliqueAttack F a b → CliqueAttack F b a := by
  rintro ⟨h, x, y, hne, ha, hb⟩
  exact ⟨h, y, x, Ne.symm hne, hb, ha⟩

theorem option_argument_mem (hF : WellFormed F) {v h : Fin n} {x : Fin (F.arity h)}
    (hx : OptionOf F v h x) : Address.atom (.argument v 0) ∈ vertices F := by
  have he := option_tree hF hx
  cases ht : F.node v with
  | hub => simp [Framework.isHub, ht, Node.isHub] at he
  | tree t => exact argument_mem ht t.tree.root

theorem feed_argument_mem {v : Fin n} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) (p : t.tree.Input) {e : Expression n}
    (he : e ∈ feedExpressions F p.val (t.feed p)) :
    ∀ a ∈ e.nodes (.feed v p.val), a ∈ vertices F := by
  intro a ha
  exact expression_mem (List.mem_append_left _ (treeExpression_mem hv p he)) ha

end Clique
end Decaf

namespace Decaf.Clique

variable {n : Nat} {F : Framework n}

private theorem option_any {k : Nat} (c : Choice k) (q : Fin k → Bool) :
    ((List.finRange k).any fun x => decide (c = some x) && q x) = c.any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  cases c <;> simp

def ReadsChoice (F : Framework n) (l : Atom n → Bool) (w : F.World) : Prop :=
  ∀ v h x, OptionOf F v h x → (l (.argument v 0) = true ↔ w h = some x)

theorem nonePositive_truth {l : Atom n → Bool} {w : F.World} (hl : ReadsChoice F l w)
    {h : Fin n} {hub : HubNode F.arity h} (hh : F.node h = .hub hub) :
    (nonePositive F h).eval l = !F.resolvedEmitter h (w h) := by
  have hbit (x : Fin (F.arity h)) :
      l (.argument (hub.options x).val 0) = decide (w h = some x) :=
    Bool.eq_iff_iff.mpr ((hl _ _ x ⟨hub, hh, rfl⟩).trans (Iff.of_eq decide_eq_true_eq).symm)
  simp only [nonePositive, hh, Expression.eval_nor]
  congr 1
  have he :
      (((List.finRange (F.arity h)).filter hub.positive).map fun x =>
        Expression.atom (Atom.argument (hub.options x).val 0)).any (fun e => e.eval l) =
      ((List.finRange (F.arity h)).any fun x => decide (w h = some x) && hub.positive x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hc⟩
      exact ⟨x, by simpa only [Expression.eval_atom, hbit] using hc, hx⟩
    · rintro ⟨x, hc, hx⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by simpa only [Expression.eval_atom, hbit] using hc⟩
  rw [he, option_any]
  simp [Framework.resolvedEmitter, HubTemplate.eval, Framework.emitterMap, hh]

private theorem andExpression_eval (l : Atom n → Bool) (t₀ t₁ t₂ : Nat)
    (a b : Expression n) :
    (Expression.nor t₂ [.nor t₀ [a], .nor t₁ [b]]).eval l = (a.eval l && b.eval l) := by
  simp [Expression.eval_nor, Bool.not_or]

def annotationLabel {v : Fin n} (p : Nat) (s : Prior v) (rs : List (Prior v))
    (l : Atom n → Bool) (x : Fin (F.arity s.val)) (a : Annotation rs.length) : Bool :=
  match a with
  | .constant b => b
  | .undefined => l (.undefined v p x.val false)
  | .emitter j => l (.emitter (rs.get j).val)

theorem goodOptions_truth {v : Fin n} (p : Nat) (q : HubTemplate) (s : Prior v)
    (rs : List (Prior v)) (beta : Fin (F.arity s.val) → Annotation rs.length)
    {l : Atom n → Bool} {w : F.World} (hl : ReadsChoice F l w) (hs : F.isHub s.val = true) :
    (goodOptions F p q s rs beta).any (fun e => e.eval l) =
      (w s.val).any (fun x =>
        if q = .presence ∨ q = .absence then true else annotationLabel (F := F) p s rs l x (beta x)) := by
  classical
  cases hh : F.node s.val with
  | tree => simp [Framework.isHub, hh, Node.isHub] at hs
  | hub hub =>
    let flag x := if q = .presence ∨ q = .absence then true
      else annotationLabel (F := F) p s rs l x (beta x)
    have hbit (x : Fin (F.arity s.val)) :
        l (.argument (hub.options x).val 0) = decide (w s.val = some x) :=
      Bool.eq_iff_iff.mpr ((hl _ _ x ⟨hub, hh, rfl⟩).trans (Iff.of_eq decide_eq_true_eq).symm)
    let term (x : Fin (F.arity s.val)) : Option (Expression n) :=
      let option := Expression.atom (Atom.argument (hub.options x).val 0)
      if q = .presence ∨ q = .absence then some option else
        match beta x with
        | .constant true => some option
        | .constant false => none
        | annotation => some (.nor (3 * x.val + 2)
            [.nor (3 * x.val) [option], .nor (3 * x.val + 1) [optionValue F p s rs x annotation]])
    have hterm (x : Fin (F.arity s.val)) :
        (term x).any (fun e => e.eval l) = (decide (w s.val = some x) && flag x) := by
      by_cases hq : q = .presence ∨ q = .absence
      · simp [term, flag, hq, hbit]
      · cases hb : beta x with
        | constant b => cases b <;> simp [term, flag, hq, hb, annotationLabel, hbit]
        | undefined => simp [term, flag, hq, hb, optionValue, annotationLabel, andExpression_eval, hbit]
        | emitter j => simp [term, flag, hq, hb, optionValue, annotationLabel, andExpression_eval, hbit]
    have hl' : ((List.finRange (F.arity s.val)).filterMap term).any (fun e => e.eval l) =
        (List.finRange (F.arity s.val)).any (fun x => (term x).any (fun e => e.eval l)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨a, ⟨x, hx⟩, ha⟩
        exact ⟨x, hx ▸ ha⟩
      · rintro ⟨x, hx⟩
        cases he : term x with
        | none => rw [he] at hx; cases hx
        | some a => exact ⟨a, ⟨x, he⟩, by simpa only [he, Option.any_some] using hx⟩
    simp only [goodOptions, hh]
    change ((List.finRange (F.arity s.val)).filterMap term).any _ = (w s.val).any flag
    rw [hl']
    simp only [hterm, option_any]

theorem feedExpressions_truth {v : Fin n} (p : Nat) (feed : Feed F.arity v)
    {l : Atom n → Bool} (a : F.Assignment) (hl : ReadsChoice F l a.choice)
    (he : ∀ h, l (.emitter h) = F.resolvedEmitter h (a.choice h))
    (hu : ∀ x, l (.undefined v p x false) = a.undefinedValue v p x)
    (hh : ∀ s ∈ feed.sources, F.isHub s.val = true)
    (hb : ∀ g, feed = .dependencyGate g → g.template = .all ∨ g.template = .any ∨
      g.template = .none) :
    (feedExpressions F p feed).any (fun e => e.eval l) =
      F.resolveFeed feed (fun s => a.choice s.val) (a.undefinedValue v p) := by
  cases feed with
  | emitter s => simp [feedExpressions, Framework.resolveFeed, Expression.eval_nor, he]
  | hubGate q s rs beta =>
    have hs := hh s (by simp [Feed.sources])
    have h := goodOptions_truth p q s rs beta hl hs
    cases q <;> simp [feedExpressions, Framework.resolveFeed, Expression.eval_nor, h, annotationLabel,
      HubTemplate.eval, he, hu] <;>
      (cases hc : a.choice s.val with
        | none => rfl
        | some x => cases hβ : beta x <;> simp [hβ])
  | dependencyGate g =>
    rcases hb g rfl with h | h | h
    · rw [feedExpressions, h, Framework.resolveFeed, g.eval_all h]
      let es := g.inputs.map (fun x => Expression.atom (Atom.emitter x.2.val))
      change (es.zipIdx.map fun (e, i) => Expression.nor i [e]).any _ =
        !(g.inputs.all fun x => F.resolvedEmitter x.2.val (a.choice x.2.val))
      calc
        _ = (es.zipIdx.map Prod.fst).any (fun e => !(e.eval l)) := by
          simp only [List.any_map, Function.comp_def, Expression.eval_nor,
            List.any_cons, List.any_nil, Bool.or_false]
        _ = _ := by
          rw [List.zipIdx_map_fst, List.not_all_eq_any_not]
          simp [es, List.any_map, Function.comp_def, he]
    · rw [feedExpressions, h, Framework.resolveFeed, g.eval_any h]
      simp [Expression.eval_nor, he, List.any_map, Function.comp_def]
    · rw [feedExpressions, h, Framework.resolveFeed, g.eval_none h]
      simp [he, List.any_map, Function.comp_def]

end Decaf.Clique

namespace Decaf.Clique

variable {n : Nat} {F : Framework n}

inductive Scope (F : Framework n) : Site n → Atom n → Prop where
  | positive {v h x} : OptionOf F v h x → Scope F (.emitter h) (.argument v 0)
  | option {v h u p x} : h.val < v.val → OptionOf F u h x →
      Scope F (.feed v p) (.argument u 0)
  | value {v h p} : h.val < v.val → (F.node h).isDependencyHub = true →
      Scope F (.feed v p) (.emitter h)
  | undetermined {v p x} : Scope F (.feed v p) (.undefined v p x false)

inductive Scoped (P : Atom n → Prop) : Expression n → Prop where
  | atom {a} : P a → Scoped P (.atom a)
  | nor {tag es} : (∀ e ∈ es, Scoped P e) → Scoped P (.nor tag es)

theorem positive_scoped (h : Fin n) : Scoped (Scope F (.emitter h)) (nonePositive F h) := by
  apply Scoped.nor
  cases hh : F.node h with
  | tree => simp
  | hub hub =>
    simp only [ List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    rintro _ ⟨x, _, rfl⟩
    exact .atom (.positive ⟨hub, hh, rfl⟩)

def DependencySources {v : Fin n} : Feed F.arity v → Prop
  | .emitter s => (F.node s.val).isDependencyHub = true
  | .hubGate _ _ rs _ => ∀ s ∈ rs, (F.node s.val).isDependencyHub = true
  | .dependencyGate g => ∀ s ∈ g.inputs.map Prod.snd, (F.node s.val).isDependencyHub = true

theorem feed_sources_dependency (hF : WellFormed F) {v : Fin n} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) (p : t.tree.Input) : DependencySources (t.feed p) := by
  have h := hF.localRules v
  unfold Framework.LocalWellFormed at h
  rw [hv] at h
  have hp := h.1 p
  cases he : t.feed p with
  | emitter => exact (he ▸ hp).1
  | hubGate => exact (he ▸ hp).2.1
  | dependencyGate g => exact fun s hs => (he ▸ hp).2.2.1 s hs

theorem good_scoped {v : Fin n} (p : Nat) (q : HubTemplate) (s : Prior v)
    (rs : List (Prior v)) (beta : Fin (F.arity s.val) → Annotation rs.length)
    (hr : ∀ s ∈ rs, (F.node s.val).isDependencyHub = true) :
    ∀ e ∈ goodOptions F p q s rs beta, Scoped (Scope F (.feed v p)) e := by
  cases hh : F.node s.val with
  | tree => simp [goodOptions, hh]
  | hub hub =>
    simp only [goodOptions, hh, List.mem_filterMap, List.mem_finRange, true_and]
    rintro e ⟨x, hx⟩
    let a := Expression.atom (Atom.argument (hub.options x).val 0)
    have ha : Scoped (Scope F (.feed v p)) a := .atom (.option s.property ⟨hub, hh, rfl⟩)
    have hand (b : Expression n) (hb : Scoped (Scope F (.feed v p)) b) :
        Scoped (Scope F (.feed v p)) (.nor (3 * x.val + 2)
          [.nor (3 * x.val) [a], .nor (3 * x.val + 1) [b]]) := by
      apply Scoped.nor
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact .nor (fun _ h => (List.mem_singleton.mp h).symm ▸ ha)
      · exact .nor (fun _ h => (List.mem_singleton.mp h).symm ▸ hb)
    by_cases hq : q = .presence ∨ q = .absence
    · rw [ite_eq_left hq] at hx
      exact (Option.some.inj hx) ▸ ha
    · rw [ite_eq_right hq] at hx
      cases he : beta x with
      | constant b =>
        cases b
        · rw [he] at hx; cases hx
        · rw [he] at hx
          exact (Option.some.inj hx) ▸ ha
      | undefined =>
        rw [he] at hx
        exact (Option.some.inj hx) ▸ hand _ (.atom .undetermined)
      | emitter j =>
        rw [he] at hx
        exact (Option.some.inj hx) ▸ hand _ (.atom (.value (rs.get j).property
          (hr (rs.get j) (List.get_mem _ _))))

theorem feed_scoped {v : Fin n} (p : Nat) (f : Feed F.arity v)
    (h : DependencySources f) :
    ∀ e ∈ feedExpressions F p f, Scoped (Scope F (.feed v p)) e := by
  cases f with
  | emitter s =>
    intro e he
    have hz := List.mem_singleton.mp he
    subst e
    exact .nor (fun e he => (List.mem_singleton.mp he).symm ▸
      Scoped.atom (.value s.property h))
  | hubGate q s rs beta =>
    have hb : Scoped (Scope F (.feed v p)) (.nor (3 * F.arity s.val) (goodOptions F p q s rs beta)) :=
      .nor (good_scoped p q s rs beta h)
    cases q <;> intro e he <;> have hz := List.mem_singleton.mp he <;> subst e
    · exact hb
    · exact hb
    · exact .nor (fun e he => (List.mem_singleton.mp he).symm ▸ hb)
    · exact .nor (fun e he => (List.mem_singleton.mp he).symm ▸ hb)
  | dependencyGate g =>
    let es := g.inputs.map (fun x => Expression.atom (Atom.emitter x.2.val))
    have hs : ∀ e ∈ es, Scoped (Scope F (.feed v p)) e := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact .atom (.value x.2.property (h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
    simp only [feedExpressions]
    cases hg : g.template with
    | all =>
      intro e he
      obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.mp he
      have hx' : x ∈ es := by
        rw [← List.zipIdx_map_fst 0 es]
        exact List.mem_map.mpr ⟨(x, i), hx, rfl⟩
      exact .nor (fun e he => (List.mem_singleton.mp he).symm ▸ hs x hx')
    | any =>
      intro e he
      exact (List.mem_singleton.mp he).symm ▸ Scoped.nor hs
    | none => exact hs
    | atLeast | wsum => simp

theorem allocated_scoped (hF : WellFormed F) {v : Fin n} {site : Site n} {e : Expression n}
    (he : (site, e) ∈ treeExpressions F v ++ emitterExpressions F v) :
    Scoped (Scope F site) e := by
  rcases List.mem_append.mp he with ht | hem
  · cases hv : F.node v with
    | hub => simp [treeExpressions, hv] at ht
    | tree t =>
      simp only [treeExpressions, hv, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map] at ht
      obtain ⟨p, d, hd, hh⟩ := ht
      have hsite : Site.feed v p.val = site := congrArg Prod.fst hh
      have hexpr : d = e := congrArg Prod.snd hh
      rw [← hsite, ← hexpr]
      exact feed_scoped p.val (t.feed p) (feed_sources_dependency hF hv p) d hd
  · unfold emitterExpressions at hem
    split at hem
    · have hh := List.mem_singleton.mp hem
      cases hh
      exact positive_scoped v
    · simp at hem

/-- A named NOR vertex carries its actual input list, which is closed under
the terms that produced it. -/
theorem Scoped.node_spec {P : Atom n → Prop} {e : Expression n} (he : Scoped P e)
    (site : Site n) {a : Address n} (ha : a ∈ e.nodes site) :
    (match a with
      | .atom b => P b
      | .auxiliary loc tag es => loc = site ∧ Scoped P (.nor tag es)) ∧
    (∀ loc tag es, a = .auxiliary loc tag es →
      ∀ sub ∈ es, sub.output loc ∈ e.nodes site) := by
  induction he with
  | atom hp =>
    rw [Expression.nodes.eq_def] at ha
    have hh := List.mem_singleton.mp ha
    cases hh
    exact ⟨hp, by simp [Expression.output]⟩
  | nor hs ih =>
    rename_i tag es
    rw [Expression.nodes.eq_def] at ha
    rcases List.mem_cons.mp ha with rfl | hm
    · refine ⟨⟨rfl, .nor hs⟩, ?_⟩
      intro loc ti ts hz sub hsub
      cases hz
      exact Expression.children_mem _ hsub (sub.output_mem _)
    · obtain ⟨sub, _, hu⟩ := List.mem_flatMap.mp hm
      obtain ⟨hp, hc⟩ := ih sub.val sub.property hu
      refine ⟨?_, fun loc ti ts hh ch hch =>
        Expression.children_mem _ sub.property (hc loc ti ts hh ch hch)⟩
      cases a <;> exact hp

def AddressValid (F : Framework n) : Address n → Prop
  | .atom (.argument v idx) => ∃ t : TreeNode F.arity v, F.node v = .tree t ∧ idx < t.tree.size
  | .atom (.emitter h) => (F.node h).isDependencyHub = true
  | .atom (.undefined ..) => True
  | .auxiliary site tag es => Scoped (Scope F site) (.nor tag es)

theorem option_address_valid (hF : WellFormed F) {v h : Fin n} {x : Fin (F.arity h)}
    (hp : OptionOf F v h x) : AddressValid F (.atom (.argument v 0)) := by
  have ht := option_tree hF hp
  cases he : F.node v with
  | tree t => exact ⟨t, he, t.tree.nonempty⟩
  | hub => simp [Framework.isHub, he, Node.isHub] at ht

theorem scope_address_valid (hF : WellFormed F) {site : Site n} {a : Atom n}
    (ha : Scope F site a) : AddressValid F (.atom a) := by
  cases ha with
  | positive hp | option _ hp => exact option_address_valid hF hp
  | value _ hv => exact hv
  | undetermined => trivial

theorem vertex_valid (hF : WellFormed F) {a : Address n} (ha : a ∈ vertices F) :
    AddressValid F a := by
  unfold vertices at ha
  simp only [List.mem_append] at ha
  rcases ha with ((ho | he) | hu) | hm
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp ho
    cases hh : F.node v with
    | hub => simp [argumentAddresses, hh] at hv
    | tree t =>
      simp only [argumentAddresses, hh, List.mem_map] at hv
      obtain ⟨x, _, rfl⟩ := hv
      exact ⟨t, hh, x.isLt⟩
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp he
    obtain ⟨⟨site, e⟩, hh, hn⟩ := List.mem_flatMap.mp hv
    have hs := ((allocated_scoped hF hh).node_spec site hn).1
    cases a with
    | atom a => exact scope_address_valid hF hs
    | auxiliary loc tag es =>
      obtain ⟨rfl, hs⟩ := hs
      exact hs
  · obtain ⟨a, _, hv⟩ := List.mem_flatMap.mp hu
    cases a with
    | auxiliary => simp [extra] at hv
    | atom a =>
      cases a with
      | argument | emitter => simp [extra] at hv
      | undefined v p x b =>
        rw [List.mem_singleton.mp hv]
        trivial
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hm
    obtain ⟨v, hv, rfl⟩ := hm
    exact hv

theorem auxiliary_input_mem {site : Site n} {tag : Nat} {es : List (Expression n)}
    (ha : Address.auxiliary site tag es ∈ vertices F) {e : Expression n} (he : e ∈ es)
    (hF : WellFormed F) : e.output site ∈ vertices F := by
  unfold vertices at ha
  simp only [List.mem_append] at ha
  rcases ha with ((ho | hn) | hu) | hm
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp ho
    cases hh : F.node v <;> simp [argumentAddresses, hh] at hv
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hn
    obtain ⟨⟨loc, root⟩, hr, hv⟩ := List.mem_flatMap.mp hv
    have hs := (allocated_scoped hF hr).node_spec loc hv
    exact expression_mem hr (hs.2 site tag es rfl e he)
  · obtain ⟨a, _, ha'⟩ := List.mem_flatMap.mp hu
    cases a with
    | auxiliary => simp [extra] at ha'
    | atom a => cases a <;> simp [extra] at ha'
  · simp at hm

end Decaf.Clique

namespace Decaf.Clique

variable {n : Nat} {F : Framework n}

noncomputable def optionOwner (F : Framework n) (v : Fin n) : Fin n :=
  @dite _ (∃ h x, OptionOf F v h x) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => v)

theorem owner_of (hF : WellFormed F) {v h : Fin n} {x : Fin (F.arity h)}
    (hx : OptionOf F v h x) : optionOwner F v = h := by
  classical
  have he : ∃ h x, OptionOf F v h x := ⟨h, x, hx⟩
  rw [optionOwner, dite_eq_left he]
  obtain ⟨y, hy⟩ := Classical.choose_spec he
  exact (option_unique hF hy hx).choose

theorem owner_ge (F : Framework n) (v : Fin n) : v.val ≤ (optionOwner F v).val := by
  classical
  unfold optionOwner
  split
  · rename_i hh
    obtain ⟨x, hub, _, hs⟩ := Classical.choose_spec hh
    have hp := (hub.options x).property
    rw [hs] at hp
    exact Nat.le_of_lt hp
  · exact Nat.le_refl _

abbrev Key := Nat × Nat × Nat
abbrev KeyLT : Key → Key → Prop := Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

theorem key_wf : WellFounded KeyLT :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf

theorem key_lt_iff {a b : Key} : KeyLT a b ↔
    a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2))) := by
  rcases a with ⟨a, j, k⟩
  rcases b with ⟨d, e, f⟩
  constructor
  · intro h
    cases h with
    | left _ _ h => exact Or.inl h
    | right _ h =>
      apply Or.inr
      refine ⟨rfl, ?_⟩
      cases h with
      | left _ _ h => exact Or.inl h
      | right _ h => exact Or.inr ⟨rfl, h⟩
  · rintro (h | ⟨he, h | ⟨he', h⟩⟩)
    · exact .left _ _ h
    · change a = d at he
      subst d
      exact .right _ (.left _ _ h)
    · change a = d at he
      change j = e at he'
      subst d
      subst e
      exact .right _ (.right _ h)

theorem key_irrefl (a : Key) : ¬ KeyLT a a := by simp [key_lt_iff]

def argumentKey (v : Fin n) (owner : Fin n) (T : ReplyTree)
    (x : T.Vertex) : Key :=
  let c := T.clusterRoot x
  if c.val = 0 then (owner.val, 3, 0) else (v.val, 2, T.size - c.val)

noncomputable def layer (F : Framework n) : Address n → Key
  | .atom (.argument v idx) =>
    match F.node v with
    | .hub _ => (v.val, 2, 0)
    | .tree t =>
      if h : idx < t.tree.size then argumentKey v (optionOwner F v) t.tree ⟨idx, h⟩
      else (v.val, 2, 0)
  | .atom (.emitter h) => (h.val, 5, 0)
  | .atom (.undefined v _ _ _) => (v.val, 0, 0)
  | .auxiliary (.emitter h) _ es => (h.val, 4, sizeOf es)
  | .auxiliary (.feed v _) _ es => (v.val, 1, sizeOf es)

theorem argument_layer {v : Fin n} {t : TreeNode F.arity v} (hv : F.node v = .tree t)
    (x : t.tree.Vertex) :
    layer F (.atom (.argument v x.val)) = argumentKey v (optionOwner F v) t.tree x := by
  simp only [layer, hv, dite_eq_left x.isLt]

theorem option_layer (hF : WellFormed F) {v h : Fin n} {x : Fin (F.arity h)}
    (hx : OptionOf F v h x) : layer F (.atom (.argument v 0)) = (h.val, 3, 0) := by
  obtain ⟨t, hv, _⟩ := option_address_valid hF hx
  change layer F (.atom (.argument v t.tree.root.val)) = _
  rw [argument_layer hv, argumentKey, t.tree.clusterRoot_root, owner_of hF hx]
  rfl

theorem mutual_layer {v : Fin n} {t : TreeNode F.arity v} (hv : F.node v = .tree t)
    {x : t.tree.Vertex} {p : Parent x} (hp : t.tree.parent x = some p)
    (hm : p.isMutual = true) :
    layer F (.atom (.argument v x.val)) = layer F (.atom (.argument v p.vertex.val)) := by
  rw [argument_layer hv, argument_layer hv]
  simp only [argumentKey, t.tree.clusterRoot_mutual hp hm]

theorem strict_layer {v : Fin n} {t : TreeNode F.arity v} (hv : F.node v = .tree t)
    {x : t.tree.Vertex} {p : Parent x} (hp : t.tree.parent x = some p)
    (hm : p.isMutual = false) :
    KeyLT (layer F (.atom (.argument v x.val))) (layer F (.atom (.argument v p.vertex.val))) := by
  rw [argument_layer hv, argument_layer hv, argumentKey, argumentKey,
    t.tree.clusterRoot_directed hp hm]
  have hx := p.earlier
  have h := t.tree.clusterRoot_le p.vertex
  have hx' := x.isLt
  have ho := owner_ge F v
  have hn : x.val ≠ 0 := by omega
  rw [ite_eq_right hn]
  split
  · apply key_lt_iff.mpr
    by_cases ho' : v.val < (optionOwner F v).val
    · exact Or.inl ho'
    · have he : v.val = (optionOwner F v).val := by omega
      exact Or.inr ⟨he, Or.inl (by decide : 2 < 3)⟩
  · have hs : t.tree.size - x.val < t.tree.size - (t.tree.clusterRoot p.vertex).val := by omega
    exact Prod.Lex.right _ (Prod.Lex.right _ hs)

theorem key_before_argument {v : Fin n} {t : TreeNode F.arity v} (hv : F.node v = .tree t)
    (x : t.tree.Vertex) {k : Key} (hk : k.1 < v.val ∨ (k.1 = v.val ∧ k.2.1 < 2)) :
    KeyLT k (layer F (.atom (.argument v x.val))) := by
  rw [argument_layer hv, argumentKey]
  have ho := owner_ge F v
  split <;> simp only [key_lt_iff] <;> omega

theorem scoped_atom_layer (hF : WellFormed F) {s : Site n} {a : Atom n}
    (ha : Scope F s a) (ls : List (Expression n)) (tag : Nat) :
    KeyLT (layer F (.atom a)) (layer F (.auxiliary s tag ls)) := by
  cases ha with
  | positive hp => rw [option_layer hF hp]; simp [layer, key_lt_iff]
  | option hl hp => rw [option_layer hF hp]; simp [layer, key_lt_iff, hl]
  | value hl _ => simp [layer, key_lt_iff, hl]
  | undetermined => simp [layer, key_lt_iff]

theorem aux_child_layer (hF : WellFormed F) {s : Site n} {tag : Nat} {es : List (Expression n)}
    (hs : Scoped (Scope F s) (.nor tag es)) {d : Expression n} (hd : d ∈ es) :
    KeyLT (layer F (d.output s)) (layer F (.auxiliary s tag es)) := by
  cases hs with
  | nor ha =>
    cases d with
    | atom a =>
      have hh := ha _ hd
      cases hh with
      | atom ha => exact scoped_atom_layer hF ha es tag
    | nor tag' ls =>
      have h := List.sizeOf_lt_of_mem hd
      have hsize : sizeOf ls < sizeOf (Expression.nor tag' ls) := by
        simp
        omega
      have hlt := Nat.lt_trans hsize h
      cases s <;> exact Prod.Lex.right _ (Prod.Lex.right _ hlt)

theorem feed_layer (hF : WellFormed F) {v : Fin n} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) (p : t.tree.Input)
    {e : Expression n} (he : e ∈ feedExpressions F p.val (t.feed p)) :
    KeyLT (layer F (e.output (.feed v p.val)))
      (layer F (.atom (.argument v (t.tree.inputTarget p).val))) := by
  apply key_before_argument hv
  have hx := feed_scoped p.val (t.feed p) (feed_sources_dependency hF hv p) e he
  cases hx with
  | nor => exact Or.inr ⟨rfl, by simp [Expression.output, layer]⟩
  | atom ha =>
    cases ha with
    | option hl hp => rw [Expression.output, option_layer hF hp]; exact Or.inl hl
    | value hl _ => exact Or.inl hl
    | undetermined => exact Or.inr ⟨rfl, by simp [Expression.output, layer]⟩

theorem attacks_order (hF : WellFormed F) (a b : Vertex F) (hab : (cliqueEncode F).att a b) :
    KeyLT (layer F a.val) (layer F b.val) ∨
      (layer F a.val = layer F b.val ∧ (cliqueEncode F).att b a) := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  change Attacks F a b at hab
  change _ ∨ (_ ∧ Attacks F b a)
  cases b with
  | auxiliary s tag es =>
    obtain ⟨d, hd, rfl⟩ := hab
    exact Or.inl (aux_child_layer hF (vertex_valid hF hb) hd)
  | atom b =>
    cases b with
    | emitter h =>
      change a = (nonePositive F h).output (.emitter h) at hab
      subst a
      left
      simp [nonePositive, Expression.output, layer, key_lt_iff]
    | undefined v p x rev =>
      change a = .atom (.undefined v p x (!rev)) at hab
      subst a
      exact Or.inr ⟨rfl, by simp [Attacks]⟩
    | argument v idx =>
      rcases hab with ⟨u, t, x, y, ht, rfl, hb', h⟩ | hf | ⟨rfl, u, rfl, hc⟩
      · injection hb' with he
        injection he with hUV hIdx
        subst v
        subst idx
        rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl, hm⟩
        · cases hm : p.isMutual with
          | false => exact Or.inl (strict_layer ht hp hm)
          | true =>
            exact Or.inr ⟨mutual_layer ht hp hm, Or.inl
              ⟨u, t, p.vertex, x, ht, rfl, rfl, Or.inr ⟨p, hp, rfl, hm⟩⟩⟩
        · exact Or.inr ⟨(mutual_layer ht hp hm).symm, Or.inl
            ⟨u, t, y, p.vertex, ht, rfl, rfl, Or.inl ⟨p, hp, rfl⟩⟩⟩
      · obtain ⟨u, t, p, e, ht, he, rfl, hb'⟩ := hf
        left
        change KeyLT (layer F (e.output (.feed u p.val))) (layer F (.atom (.argument v idx)))
        rw [hb']
        exact feed_layer hF ht p he
      · obtain ⟨h, x, y, hn, hx, hy⟩ := hc
        refine Or.inr ⟨(option_layer hF hx).trans (option_layer hF hy).symm, ?_⟩
        exact Or.inr (Or.inr ⟨rfl, v, rfl, ⟨h, y, x, Ne.symm hn, hy, hx⟩⟩)

theorem encoding_irreflexive (hF : WellFormed F) : (cliqueEncode F).Irreflexive := by
  intro x hx
  have h := attacks_order hF x x hx
  rcases h with hl | _
  · exact key_irrefl _ hl
  · rcases x with ⟨x, hxv⟩
    change Attacks F x x at hx
    cases x with
    | auxiliary s tag es =>
      obtain ⟨d, hd, he⟩ := hx
      exact key_irrefl _ (he.symm ▸ aux_child_layer hF (vertex_valid hF hxv) hd)
    | atom a =>
      cases a with
      | emitter h => simp [Attacks, nonePositive, Expression.output] at hx
      | undefined v p x b => cases b <;> simp [Attacks] at hx
      | argument v idx =>
        rcases hx with ⟨u, t, x, y, ht, hx, hy, hxy⟩ | hf | ⟨_, w, hx, h⟩
        · have he : x.val = y.val := by
            have he := hx.symm.trans hy
            injection he with he
            injection he
          exact t.tree.attacks_irrefl x (Fin.ext he ▸ hxy)
        · obtain ⟨u, t, p, e, ht, he, ha, hb⟩ := hf
          exact key_irrefl _ ((ha.symm.trans hb) ▸ feed_layer hF ht p he)
        · have hv : v = w := by injection hx with hxy; injection hxy
          exact clique_irrefl hF v (hv.symm ▸ h)

theorem encoding_preferred_iff_stable (hF : WellFormed F) (E : Vertex F → Prop) :
    (cliqueEncode F).Preferred E ↔ (cliqueEncode F).Stable E :=
  ⟨(cliqueEncode F).preferred_stable_of_order key_wf (fun x => layer F x.val)
    (attacks_order hF) (encoding_irreflexive hF), (cliqueEncode F).stable_preferred⟩

end Decaf.Clique

namespace Decaf.Clique

variable {n : Nat} {F : Framework n}

theorem reads_at_most_one {l : Address n → Bool} (hF : WellFormed F)
    (hl : Reinstates F l) {h : Fin n} {hub : HubNode F.arity h} (hh : F.node h = .hub hub)
    {x y : Fin (F.arity h)} (hx : l (.atom (.argument (hub.options x).val 0)) = true)
    (hy : l (.atom (.argument (hub.options y).val 0)) = true) : x = y := by
  apply Classical.byContradiction
  intro hn
  have ox : OptionOf F (hub.options x).val h x := ⟨hub, hh, rfl⟩
  have oy : OptionOf F (hub.options y).val h y := ⟨hub, hh, rfl⟩
  have ho : Attacks F (.atom (.argument (hub.options x).val 0))
      (.atom (.argument (hub.options y).val 0)) :=
    Or.inr (Or.inr ⟨rfl, _, rfl, h, x, y, hn, ox, oy⟩)
  exact Bool.noConfusion ((hl _ (option_argument_mem hF oy) |>.mp hy _
    (option_argument_mem hF ox) ho).symm.trans hx)

noncomputable def chosenWorld (F : Framework n) (l : Address n → Bool) (h : Fin n) :
    Choice (F.arity h) :=
  match F.node h with
  | .tree _ => none
  | .hub hub =>
    @dite _ (∃ x, l (.atom (.argument (hub.options x).val 0)) = true) (Classical.propDecidable _)
      (fun hex => some (Classical.choose hex)) (fun _ => none)

theorem chosenWorld_reads (hF : WellFormed F) {l : Address n → Bool} (hl : Reinstates F l) :
    ReadsChoice F (fun a => l (.atom a)) (chosenWorld F l) := by
  classical
  rintro v h x ⟨hub, hh, rfl⟩
  simp only [chosenWorld, hh]
  change (l (.atom (.argument (hub.options x).val 0)) = true ↔
    (@dite _ (∃ y, l (.atom (.argument (hub.options y).val 0)) = true)
      (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)) = some x)
  split
  · rename_i hex
    have hc := Classical.choose_spec hex
    exact ⟨fun hx => congrArg some (reads_at_most_one hF hl hh hc hx),
      fun hh => (Option.some.inj hh) ▸ hc⟩
  · rename_i hex
    exact ⟨fun hx => False.elim (hex ⟨x, hx⟩), fun ha => by cases ha⟩

def AttackerEquations (F : Framework n) (a : F.Assignment) (l : Fin n → Nat → Bool) : Prop :=
  ∀ (v : Fin n) (t : TreeNode F.arity v), F.node v = .tree t → ∀ x : t.tree.Vertex,
    l v x.val = true ↔
      (∀ y, t.tree.Attacks y x → l v y.val = false) ∧
      (∀ p, t.tree.inputTarget p = x → F.resolvedInputs a t p = false) ∧
      (x.val = 0 → ∀ z, CliqueAttack F z v → l z 0 = false)

theorem option_defeated_iff {l : Atom n → Bool} {w : F.World}
    (hF : WellFormed F) (hl : ReadsChoice F l w) {v h : Fin n} {x : Fin (F.arity h)}
    (hx : OptionOf F v h x) :
    (∀ z, CliqueAttack F z v → l (.argument z 0) = false) ↔
      w h = none ∨ w h = some x := by
  constructor
  · intro hnone
    cases hw : w h with
    | none => exact Or.inl rfl
    | some y =>
      rcases hx with ⟨hub, hh, hopt⟩
      by_cases he : y = x
      · exact Or.inr (congrArg some he)
      · have hy : OptionOf F (hub.options y).val h y := ⟨hub, hh, rfl⟩
        have hz := hnone _ ⟨h, y, x, he, hy, ⟨hub, hh, hopt⟩⟩
        have hh' := (hl _ _ _ hy).mpr hw
        exact False.elim (Bool.noConfusion (hz.symm.trans hh'))
  · intro hnone z
    rintro ⟨j, a, b, hab, hz, hv⟩
    obtain ⟨he, he'⟩ := option_unique hF hv hx
    subst j
    change b = x at he'
    subst b
    apply Bool.eq_false_iff.mpr
    have ht := hl _ _ _ hz
    rcases hnone with h | h
    · rw [h] at ht
      exact fun he => by cases (ht.mp he)
    · exact fun he => hab (Option.some.inj ((ht.mp he).symm.trans h))

theorem emitter_selected_truth (hF : WellFormed F) {l : Address n → Bool}
    (hl : Reinstates F l) {w : F.World} (hw : ReadsChoice F (fun a => l (.atom a)) w)
    {h : Fin n} (hh : Address.atom (.emitter h) ∈ vertices F) :
    l (.atom (.emitter h)) = F.resolvedEmitter h (w h) := by
  have hd : (F.node h).isDependencyHub = true := vertex_valid hF hh
  have haux (a) (ha : a ∈ (nonePositive F h).nodes (.emitter h)) : a ∈ vertices F :=
    expression_mem (v := h) (by simp [emitterExpressions, hd]) ha
  have hval := hl.eval_eq (.emitter h) (nonePositive F h) haux
  have hHub : ∃ hub, F.node h = .hub hub := by
    cases he : F.node h with
    | hub hub => exact ⟨hub, rfl⟩
    | tree => simp [he, Node.isDependencyHub] at hd
  obtain ⟨hub, hh'⟩ := hHub
  rw [nonePositive_truth hw hh'] at hval
  apply Bool.eq_iff_iff.mpr
  rw [hl _ hh]
  constructor
  · intro hl
    have he := hl _ (emitter_aux_mem hd) (by rfl)
    rw [hval] at he
    exact Bool.eq_true_of_ne_false (fun h => by rw [h] at he; cases he)
  · intro he q _ hq
    change q = (nonePositive F h).output (.emitter h) at hq
    rw [hq, hval, he]
    rfl

theorem original_attackers (hF : WellFormed F) {l : Address n → Bool}
    (a : F.Assignment)
    (hFeed : ∀ (v : Fin n) (t : TreeNode F.arity v), F.node v = .tree t →
      ∀ p : t.tree.Input, ((feedExpressions F p.val (t.feed p)).any
        (fun e => l (e.output (.feed v p.val)))) = F.resolvedInputs a t p)
    {v : Fin n} {t : TreeNode F.arity v} (hv : F.node v = .tree t) (x : t.tree.Vertex) :
    (∀ y ∈ vertices F, Attacks F y (.atom (.argument v x.val)) → l y = false) ↔
      (∀ y, t.tree.Attacks y x → l (.atom (.argument v y.val)) = false) ∧
      (∀ p, t.tree.inputTarget p = x → F.resolvedInputs a t p = false) ∧
      (x.val = 0 → ∀ z, CliqueAttack F z v → l (.atom (.argument z 0)) = false) := by
  constructor
  · intro hl
    refine ⟨fun y hy => hl _ (argument_mem hv y)
      (Or.inl ⟨v, t, y, x, hv, rfl, rfl, hy⟩), ?_, ?_⟩
    · intro p hp
      rw [← hFeed v t hv p]
      apply List.any_eq_false.mpr
      intro e he
      apply Bool.eq_false_iff.mp
      exact hl _ (feed_argument_mem hv p he _ (e.output_mem _))
        (Or.inr (Or.inl ⟨v, t, p, e, hv, he, rfl, by rw [hp]⟩))
    · intro hx z hz
      have hz' : Address.atom (.argument z 0) ∈ vertices F := by
        obtain ⟨h, i, _, _, hi, _⟩ := hz
        exact option_argument_mem hF (h := h) (x := i) hi
      exact hl _ hz' (Or.inr (Or.inr ⟨hx, z, rfl, hz⟩))
  · rintro ⟨ha, hi, hc⟩ y _ (ho | hf | ⟨hx, v', rfl, h⟩)
    · obtain ⟨w, t', a', b', ht, rfl, hxy, hab⟩ := ho
      have hWV : w = v := (Atom.argument.inj (Address.atom.inj hxy)).1.symm
      subst w
      have he : t' = t := Node.tree.inj (ht.symm.trans hv)
      subst t'
      have hxx : x = b' := Fin.ext (Atom.argument.inj (Address.atom.inj hxy)).2
      exact ha a' (hxx.symm ▸ hab)
    · obtain ⟨w, t', p, e, ht, he, rfl, hxy⟩ := hf
      have hWV : w = v := (Atom.argument.inj (Address.atom.inj hxy)).1.symm
      subst w
      have het : t' = t := Node.tree.inj (ht.symm.trans hv)
      subst t'
      have hpx : t.tree.inputTarget p = x := Fin.ext (Atom.argument.inj (Address.atom.inj hxy)).2.symm
      have hp := hi p hpx
      rw [← hFeed v t hv p] at hp
      exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hp e he)
    · exact hc hx v' h

theorem all_feed_truth (hF : WellFormed F) (hB : BooleanGates F)
    {l : Address n → Bool} (a : F.Assignment)
    (hr : ReadsChoice F (fun b => l (.atom b)) a.choice)
    (he : ∀ h, l (.atom (.emitter h)) = F.resolvedEmitter h (a.choice h))
    (hu : ∀ v p x, l (.atom (.undefined v p x false)) = a.undefinedValue v p x)
    (hEval : ∀ (v : Fin n) (t : TreeNode F.arity v), F.node v = .tree t →
      ∀ p : t.tree.Input, ∀ e ∈ feedExpressions F p.val (t.feed p),
        l (e.output (.feed v p.val)) = e.eval (fun b => l (.atom b))) :
    ∀ (v : Fin n) (t : TreeNode F.arity v), F.node v = .tree t →
      ∀ p : t.tree.Input, ((feedExpressions F p.val (t.feed p)).any
        (fun e => l (e.output (.feed v p.val)))) = F.resolvedInputs a t p := by
  intro v t ht p
  have h := feedExpressions_truth p.val (t.feed p) a hr he (hu v p.val)
    (F.tree_source_hub hF ht p) (hB v t ht p)
  have h' : (feedExpressions F p.val (t.feed p)).any (fun e => l (e.output (.feed v p.val))) =
      (feedExpressions F p.val (t.feed p)).any (fun e => e.eval (fun b => l (.atom b))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨e, he, ht'⟩ => ⟨e, he, (hEval v t ht p e he).symm.trans ht'⟩,
      fun ⟨e, he, ht'⟩ => ⟨e, he, (hEval v t ht p e he).trans ht'⟩⟩
  exact h'.trans h

noncomputable def setEmitterValues (F : Framework n) (w : F.World) (l : Address n → Bool) :
    Address n → Bool
  | .atom (.emitter h) => F.resolvedEmitter h (w h)
  | x => l x

theorem reinstates_to_equations (hF : WellFormed F) (hB : BooleanGates F)
    {l : Address n → Bool} (hl : Reinstates F l) :
    ∃ a : F.Assignment, ReadsChoice F (fun b => l (.atom b)) a.choice ∧
      AttackerEquations F a (fun v i => l (.atom (.argument v i))) := by
  let w := chosenWorld F l
  let l' := setEmitterValues F w l
  have hw := chosenWorld_reads hF hl
  have he (b) (hb : b ∈ vertices F) : l' b = l b := by
    cases b with
    | auxiliary => rfl
    | atom b =>
      cases b with
      | emitter h => exact (emitter_selected_truth hF hl hw hb).symm
      | argument | undefined => rfl
  have hRest : Reinstates F l' := by
    intro x hx
    rw [he x hx]
    exact (hl x hx).trans ⟨fun h y hy ha => (he y hy).trans (h y hy ha),
      fun h y hy ha => (he y hy).symm.trans (h y hy ha)⟩
  let a : F.Assignment := ⟨w, fun _ _ => false, fun v p i => l (.atom (.undefined v p i false))⟩
  refine ⟨a, hw, ?_⟩
  have hw' : ReadsChoice F (fun b => l' (.atom b)) a.choice := fun v h x hx => hw v h x hx
  have ha := all_feed_truth hF hB (l := l') a hw' (fun _ => rfl) (fun _ _ _ => rfl)
    (fun v t ht p e he => hRest.eval_eq (.feed v p.val) e (feed_argument_mem ht p he))
  intro v t ht x
  exact (hRest _ (argument_mem ht x)).trans (original_attackers hF a ha ht x)

end Decaf.Clique

namespace Decaf.Clique

variable {n : Nat} {F : Framework n}

def atomsOf (F : Framework n) (a : F.Assignment) (l : Fin n → Nat → Bool) : Atom n → Bool
  | .argument v i => l v i
  | .emitter h => F.resolvedEmitter h (a.choice h)
  | .undefined v p x rev => if rev then !a.undefinedValue v p x else a.undefinedValue v p x

noncomputable def labelsOf (F : Framework n) (a : F.Assignment) (l : Fin n → Nat → Bool) :
    Address n → Bool
  | .atom u => atomsOf F a l u
  | .auxiliary _ tag es => (Expression.nor tag es).eval (atomsOf F a l)

theorem equations_to_reinstates (hF : WellFormed F) (hB : BooleanGates F)
    {a : F.Assignment} {l : Fin n → Nat → Bool} (h : AttackerEquations F a l)
    (hc : ReadsChoice F (atomsOf F a l) a.choice) : Reinstates F (labelsOf F a l) := by
  let labels := labelsOf F a l
  have hEval (site : Site n) (e : Expression n) :
      labels (e.output site) = e.eval (atomsOf F a l) := by
    cases e with
    | atom => simp [labels, labelsOf, Expression.output]
    | nor => rfl
  have hFeed := all_feed_truth (l := labels) hF hB a hc (fun _ => rfl)
    (fun _ _ _ => rfl) (fun v _ _ p e _ => hEval (.feed v p.val) e)
  intro x hx
  cases x with
  | auxiliary site tag es =>
    change (Expression.nor tag es).eval (atomsOf F a l) = true ↔ _
    rw [eval_nor_iff]
    constructor
    · intro hh y _ hy
      obtain ⟨e, he, rfl⟩ := hy
      exact (hEval site e).trans (hh e he)
    · intro hh e he
      exact (hEval site e).symm.trans
        (hh _ (auxiliary_input_mem hx he hF) (show ∃ d ∈ es, e.output site = d.output site from ⟨e, he, rfl⟩))
  | atom x =>
    cases x with
    | argument v idx =>
      obtain ⟨t, hv, hb⟩ := vertex_valid hF hx
      exact (h v t hv ⟨idx, hb⟩).trans (original_attackers hF (l := labels) a hFeed hv ⟨idx, hb⟩).symm
    | emitter h =>
      have hd : (F.node h).isDependencyHub = true := vertex_valid hF hx
      cases hb : F.node h with
      | tree => simp [hb, Node.isDependencyHub] at hd
      | hub hub =>
        have he : labelsOf F a l ((nonePositive F h).output (.emitter h)) =
            !F.resolvedEmitter h (a.choice h) :=
          (hEval (.emitter h) (nonePositive F h)).trans (nonePositive_truth hc hb)
        change F.resolvedEmitter h (a.choice h) = true ↔ _
        constructor
        · intro ht y _ hy
          change y = (nonePositive F h).output (.emitter h) at hy
          rw [hy, he, ht]
          rfl
        · intro ht
          have h' := ht _ (emitter_aux_mem hd) (by rfl)
          rw [he] at h'
          exact Bool.eq_true_of_ne_false (fun hf => by rw [hf] at h'; cases h')
    | undefined v p x rev =>
      have he := undefined_opposite_mem hx
      constructor
      · intro ht y _ hy
        change y = .atom (.undefined v p x (!rev)) at hy
        subst y
        cases rev <;> simpa [labelsOf, atomsOf] using ht
      · intro ht
        have hh := ht _ he (by rfl)
        cases rev <;> simpa [labelsOf, atomsOf] using hh

def IsOption (F : Framework n) (v : Fin n) (idx : Nat) : Prop :=
  idx = 0 ∧ ∃ h x, OptionOf F v h x

/-- A resolution's observation uses the selected option at an option root
and the internal label at every other original argument. -/
def ResolutionIn (F : Framework n) (σ : F.JointChoiceResolution) (u : F.Argument) : Prop :=
  (∃ h x, u.index.val = 0 ∧ OptionOf F u.vertex h x ∧ σ.choice h = some x) ∨
    (¬ IsOption F u.vertex u.index.val ∧ F.resLabel σ u = true)

theorem resolution_option {σ : F.JointChoiceResolution} {u : F.Argument} {h : Fin n}
    {x : Fin (F.arity h)} (hF : WellFormed F) (hroot : u.index.val = 0)
    (hx : OptionOf F u.vertex h x) :
    ResolutionIn F σ u ↔ σ.choice h = some x := by
  constructor
  · rintro (⟨j, y, _, hy, hs⟩ | ⟨hn, _⟩)
    · obtain ⟨he, he'⟩ := option_unique hF hy hx
      subst j
      change y = x at he'
      exact he' ▸ hs
    · exact False.elim (hn ⟨hroot, h, x, hx⟩)
  · exact fun he => Or.inl ⟨h, x, hroot, hx, he⟩

theorem resolution_ordinary {σ : F.JointChoiceResolution} {u : F.Argument}
    (h : ¬ IsOption F u.vertex u.index.val) :
    ResolutionIn F σ u ↔ F.resLabel σ u = true := by
  constructor
  · rintro (⟨j, y, hr, hy, _⟩ | ⟨_, hb⟩)
    · exact False.elim (h ⟨hr, j, y, hy⟩)
    · exact hb
  · exact fun h' => Or.inr ⟨h, h'⟩

noncomputable def withoutClique (F : Framework n) (a : F.Assignment)
    (l : Fin n → Nat → Bool) (v : Fin n) (idx : Nat) : Bool :=
  match F.node v with
  | .hub _ => l v idx
  | .tree t =>
    if idx = 0 then
      @decide ((∀ y, t.tree.Attacks y t.tree.root → l v y.val = false) ∧
        (∀ p, t.tree.inputTarget p = t.tree.root → F.resolvedInputs a t p = false))
        (Classical.propDecidable _)
    else l v idx

theorem withoutClique_other {a : F.Assignment} {l : Fin n → Nat → Bool} {v : Fin n}
    {t : TreeNode F.arity v} (hv : F.node v = .tree t) {idx : Nat} (hi : idx ≠ 0) :
    withoutClique F a l v idx = l v idx := by simp [withoutClique, hv, hi]

theorem withoutClique_root {a : F.Assignment} {l : Fin n → Nat → Bool} {v : Fin n}
    {t : TreeNode F.arity v} (hv : F.node v = .tree t) :
    withoutClique F a l v 0 = true ↔
      (∀ y, t.tree.Attacks y t.tree.root → l v y.val = false) ∧
      (∀ p, t.tree.inputTarget p = t.tree.root → F.resolvedInputs a t p = false) := by
  classical
  simp [withoutClique, hv]

theorem withoutClique_mono {a : F.Assignment} {l : Fin n → Nat → Bool}
    (h : AttackerEquations F a l) {v : Fin n} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) (x : t.tree.Vertex) (hx : l v x.val = true) :
    withoutClique F a l v x.val = true := by
  by_cases hr : x.val = 0
  · have he : x = t.tree.root := Fin.ext hr
    rw [he] at hx
    rw [hr, withoutClique_root hv]
    exact ⟨((h v t hv t.tree.root).mp hx).1, ((h v t hv t.tree.root).mp hx).2.1⟩
  · simpa only [withoutClique_other hv hr] using hx

theorem withoutClique_ordinary {a : F.Assignment} {l : Fin n → Nat → Bool}
    (h : AttackerEquations F a l) {v : Fin n} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) (x : t.tree.Vertex) (hx : ¬ IsOption F v x.val) :
    withoutClique F a l v x.val = l v x.val := by
  by_cases hr : x.val = 0
  · have he : x = t.tree.root := Fin.ext hr
    subst x
    apply Bool.eq_iff_iff.mpr
    refine ⟨?_, withoutClique_mono h hv t.tree.root⟩
    intro hh
    obtain ⟨ha, hi⟩ := (withoutClique_root hv).mp hh
    apply (h v t hv t.tree.root).mpr
    refine ⟨ha, hi, fun _ z hz => ?_⟩
    obtain ⟨j, _, k, _, _, hk⟩ := hz
    exact False.elim (hx ⟨rfl, j, k, hk⟩)
  · exact withoutClique_other hv hr

theorem withoutClique_binary {a : F.Assignment} {l : Fin n → Nat → Bool}
    (h : AttackerEquations F a l) {v : Fin n} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) :
    t.tree.BinaryLabelling t.tree.Attacks (F.resolvedInputs a t)
      (fun x => withoutClique F a l v x.val) := by
  intro x
  by_cases hx : x.val = 0
  · have he : x = t.tree.root := Fin.ext hx
    subst x
    change withoutClique F a l v 0 = true ↔ _
    rw [withoutClique_root hv]
    have ha (y : t.tree.Vertex) (hy : t.tree.Attacks y t.tree.root) :
        withoutClique F a l v y.val = l v y.val := by
      have hn : y.val ≠ 0 := fun a => by
        have he : y = t.tree.root := Fin.ext a
        exact t.tree.attacks_irrefl _ (he ▸ hy)
      exact withoutClique_other hv hn
    exact ⟨fun ⟨hr, hi⟩ => ⟨fun y hy => (ha y hy).trans (hr y hy), hi⟩,
      fun ⟨hr, hi⟩ => ⟨fun y hy => (ha y hy).symm.trans (hr y hy), hi⟩⟩
  · simp only [withoutClique_other hv hx]
    constructor
    · intro hL
      have ⟨ha, hi, _⟩ := (h v t hv x).mp hL
      refine ⟨fun y hy => ?_, hi⟩
      by_cases hr : y.val = 0
      · have hh : y = t.tree.root := Fin.ext hr
        subst y
        apply Bool.eq_false_iff.mpr
        intro hroot
        have hh := ((withoutClique_root hv).mp hroot).1 x (t.tree.root_attacks_mutual hy)
        exact Bool.noConfusion (hh.symm.trans hL)
      · exact (withoutClique_other hv hr).trans (ha y hy)
    · rintro ⟨ha, hi⟩
      apply (h v t hv x).mpr
      exact ⟨fun y hy => Bool.eq_false_iff.mpr (fun h' =>
        Bool.noConfusion ((ha y hy).symm.trans (withoutClique_mono h hv y h'))),
        hi, fun h => False.elim (hx h)⟩

/-- A Boolean labelling of the clique induces strict orientations after
clique-only attacks are removed. Newly accepted option roots can only
attack their mutual neighbours, which were already rejected. -/
theorem resolution_from_equations {a : F.Assignment} {l : Fin n → Nat → Bool}
    (hF : WellFormed F) (h : AttackerEquations F a l)
    (hs : ReadsChoice F (atomsOf F a l) a.choice) :
    ∃ σ : F.JointChoiceResolution, ∀ u : F.Argument,
      ResolutionIn F σ u ↔ l u.vertex u.index.val = true := by
  classical
  let orientation (v : Fin n) (i : Nat) : Bool :=
    match hv : F.node v with
    | .hub _ => false
    | .tree t =>
      if hi : i < t.tree.size then
        Classical.choose (t.tree.orient_labelling (withoutClique_binary h hv)) ⟨i, hi⟩
      else false
  let b : F.Assignment := { a with orientation := orientation }
  have hL {v : Fin n} {t : TreeNode F.arity v} (hv : F.node v = .tree t) (x : t.tree.Vertex) :
      F.resolvedAt b v x.val = withoutClique F a l v x.val := by
    rw [F.resolvedAt_tree b hv x]
    have hr : (fun y : t.tree.Vertex => orientation v y.val) =
        Classical.choose (t.tree.orient_labelling (withoutClique_binary h hv)) := by
      funext y
      unfold orientation
      split
      · rename_i hh
        rw [hv] at hh
        cases hh
      · rename_i t' hh
        have he : t' = t := Node.tree.inj (hh.symm.trans hv)
        subst t'
        rw [dite_eq_left y.isLt]
    exact hr.symm ▸ Classical.choose_spec (t.tree.orient_labelling (withoutClique_binary h hv)) x
  have hroot {v : Fin n} (hv : F.isHub v = false) :
      F.resolvedAt b v 0 = withoutClique F a l v 0 := by
    cases ht : F.node v with
    | tree t => exact hL ht t.tree.root
    | hub => simp [Framework.isHub, Node.isHub, ht] at hv
  have valid (v : Fin n) : F.allows b v (b.choice v) := by
    cases hv : F.node v with
    | tree => simp [Framework.allows, hv]
    | hub hub =>
      unfold Framework.allows
      rw [hv]
      change Hub.All _ _ (a.choice v)
      cases hc : a.choice v with
      | some x =>
        have ho : OptionOf F (hub.options x).val v x := ⟨hub, hv, rfl⟩
        have hx := (hs _ _ _ ho).mpr hc
        have ht := option_tree hF ho
        change F.resolvedAt b (hub.options x).val 0 = true
        rw [hroot ht]
        cases hv' : F.node (hub.options x).val with
        | tree t => exact withoutClique_mono h hv' t.tree.root hx
        | hub => simp [Framework.isHub, Node.isHub, hv'] at ht
      | none =>
        apply Or.inl
        intro x
        have ho : OptionOf F (hub.options x).val v x := ⟨hub, hv, rfl⟩
        have ht := option_tree hF ho
        change F.resolvedAt b (hub.options x).val 0 = false
        rw [hroot ht]
        apply Bool.eq_false_iff.mpr
        intro hh
        cases hv' : F.node (hub.options x).val with
        | hub => simp [Framework.isHub, Node.isHub, hv'] at ht
        | tree t =>
          obtain ⟨ha, hi⟩ := (withoutClique_root hv').mp hh
          have hn := (option_defeated_iff hF hs ho).mpr (Or.inl hc)
          have he := (h _ t hv' t.tree.root).mpr ⟨ha, hi, fun _ => hn⟩
          have hf := (hs _ _ _ ho).mp he
          rw [hc] at hf
          cases hf
  let σ : F.JointChoiceResolution := ⟨b, valid⟩
  refine ⟨σ, ?_⟩
  intro u
  by_cases ho : IsOption F u.vertex u.index.val
  · obtain ⟨hr, j, x, hx⟩ := ho
    rw [resolution_option hF hr hx, hr]
    exact (hs u.vertex j x hx).symm
  · rw [resolution_ordinary ho]
    change F.resolvedAt b u.vertex u.index.val = true ↔ _
    rw [hL u.inTree u.index, withoutClique_ordinary h u.inTree u.index ho]

end Decaf.Clique

namespace Decaf.Clique

variable {n : Nat} {F : Framework n}

/-- The option root loses its clique slot whenever a distinct option of
the same hub has been selected. -/
def Blocked (F : Framework n) (w : F.World) (v : Fin n) : Prop :=
  ∃ (h : Fin n) (x y : Fin (F.arity h)), x ≠ y ∧ OptionOf F v h x ∧ w h = some y

theorem blocked_iff_attacked {l : Atom n → Bool} {w : F.World}
    (h : ReadsChoice F l w) {v : Fin n} :
    ¬ Blocked F w v ↔ ∀ z, CliqueAttack F z v → l (.argument z 0) = false := by
  constructor
  · intro hn z
    rintro ⟨j, x, y, hxy, hx, hy⟩
    exact Bool.eq_false_iff.mpr (fun he => hn ⟨j, y, x, hxy.symm, hy, (h _ _ _ hx).mp he⟩)
  · intro hn
    rintro ⟨j, x, y, hxy, hx, hc⟩
    have hx' := hx
    obtain ⟨hub, hh, _⟩ := hx'
    have hy : OptionOf F (hub.options y).val j y := ⟨hub, hh, rfl⟩
    exact Bool.noConfusion ((hn _ ⟨j, y, x, hxy.symm, hy, hx⟩).symm.trans ((h _ _ _ hy).mpr hc))

theorem selected_unblocked (hF : WellFormed F) {w : F.World} {v h : Fin n}
    {x : Fin (F.arity h)} (hx : OptionOf F v h x) (hs : w h = some x) :
    ¬ Blocked F w v := by
  rintro ⟨j, a, b, hn, ha, hb⟩
  obtain ⟨he, he'⟩ := option_unique hF ha hx
  subst j
  change a = x at he'
  subst x
  exact hn (Option.some.inj (hs.symm.trans hb))

theorem exhaustive_resolved_true (hF : WellFormed F) (hE : UnattackedExhaustiveness F)
    (a : F.Assignment) {v : Fin n} {hub : HubNode F.arity v} (hv : F.node v = .hub hub)
    {s : Prior v} (he : hub.exhaustive = some s) : F.resolvedAt a s.val 0 = true := by
  have hHub : F.isHub v = true := by simp [Framework.isHub, hv, Node.isHub]
  have ht := F.incoming_tree hF hHub (F.exhaustive_incoming hv he)
  cases htn : F.node s.val with
  | hub => simp [Framework.isHub, htn, Node.isHub] at ht
  | tree t =>
    obtain ⟨ha, hi⟩ := hE v hub hv s he t htn
    have h := t.tree.resolved_original_labelling (fun x => a.orientation s.val x.val)
      (F.resolvedInputs a t) t.tree.root
    have he := F.resolvedAt_tree a htn t.tree.root
    exact he.trans (h.mpr ⟨fun y hy => False.elim (ha y hy), fun p hp => False.elim (hi p hp)⟩)

theorem selected_internally_in {σ : F.JointChoiceResolution} {v h : Fin n} {x : Fin (F.arity h)}
    (hx : OptionOf F v h x) (hs : σ.choice h = some x) :
    F.resolvedAt σ.toAssignment v 0 = true := by
  obtain ⟨hub, hh, ho⟩ := hx
  have hc := σ.valid h
  rw [hs] at hc
  simpa only [Framework.allows, hh, Hub.All, ho] using hc

theorem empty_hub_options_out (hF : WellFormed F) (hE : UnattackedExhaustiveness F)
    {σ : F.JointChoiceResolution} {v h : Fin n} {x : Fin (F.arity h)}
    (hx : OptionOf F v h x) (hn : σ.choice h = none) :
    F.resolvedAt σ.toAssignment v 0 = false := by
  obtain ⟨hub, hh, ho⟩ := hx
  have hc := σ.valid h
  rw [hn] at hc
  simp only [Framework.allows, hh, Hub.All] at hc
  rcases hc with ha | he
  · exact ho ▸ ha x
  · cases ht : hub.exhaustive with
    | none => simp [ht] at he
    | some s => simp [ht, exhaustive_resolved_true hF hE σ.toAssignment hh ht] at he

def NeedsRepair (F : Framework n) (σ : F.JointChoiceResolution) (v : Fin n) : Prop :=
  Blocked F σ.choice v ∧ F.resolvedAt σ.toAssignment v 0 = true

/-- Keep the internal labelling whenever it already satisfies the clique
block. Otherwise evaluate the same local orientations with the additional
root attacker. No other reply tree reads these local non-option labels. -/
noncomputable def projected (F : Framework n) (σ : F.JointChoiceResolution)
    (v : Fin n) (i : Nat) : Bool :=
  @ite _ (NeedsRepair F σ v) (Classical.propDecidable _)
    (match F.node v with
    | .hub _ => false
    | .tree t =>
      if h : i < t.tree.size then
        t.tree.withRootBlock.resolvedTree (fun x => σ.orientation v x.val)
          (t.tree.blockInputs true (F.resolvedInputs σ.toAssignment t)) ⟨i, h⟩
      else false)
    (F.resolvedAt σ.toAssignment v i)

theorem projected_local (σ : F.JointChoiceResolution) {v : Fin n} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) (x : t.tree.Vertex) :
    projected F σ v x.val = true ↔
      (∀ y, t.tree.Attacks y x → projected F σ v y.val = false) ∧
      (∀ p, t.tree.inputTarget p = x → F.resolvedInputs σ.toAssignment t p = false) ∧
      (x.val = 0 → ¬ Blocked F σ.choice v) := by
  classical
  by_cases hr : NeedsRepair F σ v
  · have hp (y : t.tree.Vertex) : projected F σ v y.val =
        t.tree.withRootBlock.resolvedTree (fun x => σ.orientation v x.val)
          (t.tree.blockInputs true (F.resolvedInputs σ.toAssignment t)) y := by
      simp only [projected, hr, ite_true, hv, dite_eq_left y.isLt]
      rfl
    simp only [hp]
    let r : t.tree.withRootBlock.Orientation := fun y => σ.orientation v y.val
    let i := t.tree.blockInputs true (F.resolvedInputs σ.toAssignment t)
    have h := (t.tree.rootBlock_binary).mp (t.tree.withRootBlock.resolved_original_labelling r i) x
    exact h.trans (and_congr_right (fun _ => and_congr_right (fun _ =>
      ⟨fun ht hz => False.elim (Bool.noConfusion (ht (Fin.ext hz))),
        fun hn he => False.elim (hn (congrArg Fin.val he) hr.1)⟩)))
  · have hp (y : t.tree.Vertex) : projected F σ v y.val =
        t.tree.resolvedTree (fun x => σ.orientation v x.val) (F.resolvedInputs σ.toAssignment t) y := by
      rw [projected, ite_eq_right hr, F.resolvedAt_tree σ.toAssignment hv]
    simp only [hp]
    have h := t.tree.resolved_original_labelling (fun y => σ.orientation v y.val)
      (F.resolvedInputs σ.toAssignment t) x
    constructor
    · intro hx
      obtain ⟨ha, hi⟩ := h.mp hx
      refine ⟨ha, hi, fun hroot hh => hr ⟨hh, ?_⟩⟩
      have he := (F.resolvedAt_tree σ.toAssignment hv x).trans hx
      simpa only [hroot] using he
    · exact fun ⟨ha, hi, _⟩ => h.mpr ⟨ha, hi⟩

theorem projected_reads (hF : WellFormed F) (hE : UnattackedExhaustiveness F)
    (σ : F.JointChoiceResolution) :
    ReadsChoice F (atomsOf F σ.toAssignment (projected F σ)) σ.choice := by
  classical
  intro v h x hx
  have hv := option_tree hF hx
  cases ht : F.node v with
  | hub => simp [Framework.isHub, Node.isHub, ht] at hv
  | tree t =>
    change projected F σ v 0 = true ↔ _
    constructor
    · intro hl
      have hp := (projected_local σ ht t.tree.root).mp hl
      have hn := hp.2.2 rfl
      have hnr : ¬ NeedsRepair F σ v := fun h => hn h.1
      have he : F.resolvedAt σ.toAssignment v 0 = true := by
        simpa only [projected, ite_eq_right hnr] using hl
      cases hs : σ.choice h with
      | none => exact False.elim (Bool.noConfusion
          ((empty_hub_options_out hF hE hx hs).symm.trans he))
      | some y =>
        have hxy : x = y := Classical.byContradiction fun hh => hn ⟨h, x, y, hh, hx, hs⟩
        exact congrArg some hxy.symm
    · intro hs
      have hn := selected_unblocked hF hx hs
      have hnr : ¬ NeedsRepair F σ v := fun hh => hn hh.1
      simpa only [projected, ite_eq_right hnr] using selected_internally_in hx hs

theorem projected_equations (hF : WellFormed F) (hE : UnattackedExhaustiveness F)
    (σ : F.JointChoiceResolution) : AttackerEquations F σ.toAssignment (projected F σ) := by
  intro v t hv x
  refine (projected_local σ hv x).trans
    (and_congr_right (fun _ => and_congr_right (fun _ => ?_)))
  exact ⟨fun h hx => (blocked_iff_attacked (projected_reads hF hE σ)).mp (h hx),
    fun h hx => (blocked_iff_attacked (projected_reads hF hE σ)).mpr (h hx)⟩

end Decaf.Clique

namespace Decaf.Clique

variable {n : Nat} {F : Framework n}

/-- When an internally accepted option was passed over, selecting it
preserves the whole upstream prefix, including its reply tree. -/
theorem switch_to_option (σ : F.JointChoiceResolution) {v h : Fin n}
    {x : Fin (F.arity h)} (hx : OptionOf F v h x)
    (hin : F.resolvedAt σ.toAssignment v 0 = true) :
    ∃ τ : F.JointChoiceResolution, τ.choice h = some x ∧
      ∀ u, u.val < h.val → F.AgreesAt σ.toAssignment τ.toAssignment u := by
  classical
  obtain ⟨hub, hh, he⟩ := hx
  let seed := F.put σ.toAssignment h (some x) (σ.orientation h) (σ.undefinedValue h)
  let lock (v : Fin n) := v.val ≤ h.val
  let b := F.completion seed lock
  have ha (u : Fin n) (hu : u.val < h.val) : F.AgreesAt σ.toAssignment b u := by
    have hn : h ≠ u := fun he => by rw [← he] at hu; omega
    obtain ⟨h₁, h₂, h₃⟩ := F.put_other (a := σ.toAssignment)
      (c := some x) (r := σ.orientation h) (d := σ.undefinedValue h) hn
    obtain ⟨e₁, e₂, e₃⟩ := F.completion_locked (seed := seed) (locked := lock) (Nat.le_of_lt hu)
    exact ⟨h₁.trans e₁, h₂.trans e₂, h₃.trans e₃⟩
  have hch : b.choice h = some x :=
    (F.completion_locked (seed := seed) (locked := lock) (Nat.le_refl _)).1.symm.trans F.put_at.1
  have hv (u : Fin n) : F.allows b u (b.choice u) := by
    by_cases hu : u.val < h.val
    · rw [← (ha u hu).1]
      exact (F.allows_prefix (fun s hs => ha s (Nat.lt_trans hs hu))).mp (σ.valid u)
    · by_cases hEq : u = h
      · subst u
        rw [hch]
        apply (F.allows_prefix (a := σ.toAssignment) (b := b) ha).mp
        simpa only [Framework.allows, hh, Hub.All, he] using hin
      · have hn : ¬ lock u := by
          have ht : u.val ≠ h.val := fun h => hEq (Fin.ext h)
          change ¬ u.val ≤ h.val
          omega
        exact F.completion_open hn
  exact ⟨⟨b, hv⟩, hch, ha⟩

theorem resolution_to_preferred_observation (hF : WellFormed F) (hE : UnattackedExhaustiveness F)
    (hB : BooleanGates F) (σ : F.JointChoiceResolution) (u : F.Argument) :
    ∃ E : Vertex F → Prop, (cliqueEncode F).Preferred E ∧
      (E (original F u) ↔ ResolutionIn F σ u) := by
  classical
  have use (τ : F.JointChoiceResolution)
      (hq : projected F τ u.vertex u.index.val = true ↔ ResolutionIn F σ u) :
      ∃ E : Vertex F → Prop, (cliqueEncode F).Preferred E ∧
        (E (original F u) ↔ ResolutionIn F σ u) := by
    let E (a : Vertex F) := labelsOf F τ.toAssignment (projected F τ) a.val = true
    have hp := equations_to_reinstates hF hB (projected_equations hF hE τ)
      (projected_reads hF hE τ)
    exact ⟨E, (cliqueEncode F).stable_preferred (stable_of_raw_reinstates hp), hq⟩
  by_cases hop : IsOption F u.vertex u.index.val
  · obtain ⟨hr, h, x, hx⟩ := hop
    apply use σ
    rw [resolution_option hF hr hx, hr]
    exact projected_reads hF hE σ u.vertex h x hx
  · by_cases hRepair : NeedsRepair F σ u.vertex
    · obtain ⟨h, x, _, _, hx, _⟩ := hRepair.1
      obtain ⟨τ, hc, ha⟩ := switch_to_option σ hx hRepair.2
      have hlt : u.vertex.val < h.val := by
        obtain ⟨hub, _, he⟩ := hx
        have hl := (hub.options x).property
        rwa [he] at hl
      have hAgree : F.resolvedAt σ.toAssignment u.vertex u.index.val =
          F.resolvedAt τ.toAssignment u.vertex u.index.val :=
        F.resolvedAt_congr (ha _ hlt).2.1 (ha _ hlt).2.2
          (fun s _ => (ha s.val (Nat.lt_trans s.property hlt)).1) _
      have hn : ¬ NeedsRepair F τ u.vertex := fun h => selected_unblocked hF hx hc h.1
      apply use τ
      rw [resolution_ordinary hop, projected, ite_eq_right hn]
      change F.resolvedAt τ.toAssignment u.vertex u.index.val = true ↔
        F.resolvedAt σ.toAssignment u.vertex u.index.val = true
      rw [hAgree]
    · apply use σ
      rw [resolution_ordinary hop, projected, ite_eq_right hRepair]
      rfl

theorem preferred_to_resolution_observation (hF : WellFormed F) (hB : BooleanGates F)
    {E : Vertex F → Prop} (hE : (cliqueEncode F).Preferred E) :
    ∃ σ : F.JointChoiceResolution, ∀ u : F.Argument, ResolutionIn F σ u ↔ E (original F u) := by
  classical
  let l (x : Address n) := @decide (∃ h : x ∈ vertices F, E ⟨x, h⟩) (Classical.propDecidable _)
  have htrue (v : Vertex F) : l v.val = true ↔ E v := by
    dsimp only [l]
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨v.property, he⟩⟩
  have he : (fun x : Vertex F => l x.val = true) = E :=
    funext (fun x => propext (htrue x))
  have hstable := (encoding_preferred_iff_stable hF E).mp hE
  have hl : Reinstates F l := raw_reinstates_of_stable l (he.symm ▸ hstable)
  obtain ⟨a, hs, h⟩ := reinstates_to_equations hF hB hl
  obtain ⟨σ, hσ⟩ := resolution_from_equations hF h hs
  exact ⟨σ, fun u => (hσ u).trans (htrue (original F u))⟩

theorem attacked_iff_omitted (hF : WellFormed F) {E : Vertex F → Prop}
    (hp : (cliqueEncode F).Preferred E) (u : Vertex F) :
    (cliqueEncode F).Attacked E u ↔ ¬ E u := by
  have h := (encoding_preferred_iff_stable hF E).mp hp
  exact ⟨fun ⟨x, hx, ha⟩ hu => h.1 x u hx hu ha, h.2 u⟩

end Decaf.Clique

namespace Decaf

/-- Remark 2, with both decided sceptical labels. The complement of these
two tests is UNDEC. Option roots are read by selection. -/
theorem theorem3_clique_preferred_equivalence {n : Nat} {F : Framework n}
    (hF : WellFormed F) (hE : Clique.UnattackedExhaustiveness F) (hB : Clique.BooleanGates F)
    (u : F.Argument) :
    (sceptPrefIn (cliqueEncode F) (Clique.original F u) ↔
      ∀ σ : F.JointChoiceResolution, Clique.ResolutionIn F σ u) ∧
    (sceptPrefOut (cliqueEncode F) (Clique.original F u) ↔
      ∀ σ : F.JointChoiceResolution, ¬ Clique.ResolutionIn F σ u) := by
  constructor
  · constructor
    · intro h σ
      obtain ⟨E, hP, hObs⟩ := Clique.resolution_to_preferred_observation hF hE hB σ u
      exact hObs.mp (h E hP)
    · intro h E hP
      obtain ⟨σ, hObs⟩ := Clique.preferred_to_resolution_observation hF hB hP
      exact (hObs u).mp (h σ)
  · constructor
    · intro h σ hσ
      obtain ⟨E, hP, hObs⟩ := Clique.resolution_to_preferred_observation hF hE hB σ u
      exact (Clique.attacked_iff_omitted hF hP _).mp (h E hP) (hObs.mpr hσ)
    · intro h E hP
      obtain ⟨σ, hObs⟩ := Clique.preferred_to_resolution_observation hF hB hP
      exact (Clique.attacked_iff_omitted hF hP _).mpr (fun hu => h σ ((hObs u).mpr hu))

theorem theorem3_nonoption {n : Nat} {F : Framework n}
    (hF : WellFormed F) (hE : Clique.UnattackedExhaustiveness F) (hB : Clique.BooleanGates F)
    (u : F.Argument) (hu : ¬ Clique.IsOption F u.vertex u.index.val) :
    (sceptPrefIn (cliqueEncode F) (Clique.original F u) ↔
      ∀ σ : F.JointChoiceResolution, F.resLabel σ u = true) ∧
    (sceptPrefOut (cliqueEncode F) (Clique.original F u) ↔
      ∀ σ : F.JointChoiceResolution, F.resLabel σ u = false) := by
  obtain ⟨hi, ho⟩ := theorem3_clique_preferred_equivalence hF hE hB u
  simpa only [Clique.resolution_ordinary hu, ← Bool.eq_false_iff] using And.intro hi ho

theorem theorem3_option {n : Nat} {F : Framework n}
    (hF : WellFormed F) (hE : Clique.UnattackedExhaustiveness F) (hB : Clique.BooleanGates F)
    (u : F.Argument) {h : Fin n} {x : Fin (F.arity h)}
    (hr : u.index.val = 0) (hx : Clique.OptionOf F u.vertex h x) :
    (sceptPrefIn (cliqueEncode F) (Clique.original F u) ↔
      ∀ σ : F.JointChoiceResolution, σ.choice h = some x) ∧
    (sceptPrefOut (cliqueEncode F) (Clique.original F u) ↔
      ∀ σ : F.JointChoiceResolution, σ.choice h ≠ some x) := by
  simpa only [Clique.resolution_option hF hr hx] using
    theorem3_clique_preferred_equivalence hF hE hB u

end Decaf

namespace Decaf

noncomputable def scepticalLabel (accepted rejected : Prop) : Label :=
  @ite _ accepted (Classical.propDecidable _) .in_
    (@ite _ rejected (Classical.propDecidable _) .out .undec)

/-- The complete three-valued sceptical labels agree, including UNDEC
when neither of the two unanimity tests holds. -/
theorem theorem3_three_valued {n : Nat} {F : Framework n}
    (hF : WellFormed F) (hE : Clique.UnattackedExhaustiveness F) (hB : Clique.BooleanGates F)
    (u : F.Argument) :
    scepticalLabel (sceptPrefIn (cliqueEncode F) (Clique.original F u))
      (sceptPrefOut (cliqueEncode F) (Clique.original F u)) =
    scepticalLabel (∀ σ : F.JointChoiceResolution, Clique.ResolutionIn F σ u)
      (∀ σ : F.JointChoiceResolution, ¬ Clique.ResolutionIn F σ u) := by
  obtain ⟨hi, ho⟩ := theorem3_clique_preferred_equivalence hF hE hB u
  rw [propext hi, propext ho]

namespace Clique

variable {n : Nat} {F : Framework n}

/-- When a hub's exhaustiveness argument is rejected under `σ`, choosing `none`
(`⊥`) is admissible and preserves the whole upstream prefix. -/
theorem switch_to_none (σ : F.JointChoiceResolution) {h : Fin n}
    {hub : HubNode F.arity h} (hh : F.node h = .hub hub) {e : Prior h}
    (he : hub.exhaustive = some e)
    (hout : F.resolvedAt σ.toAssignment e.val 0 = false) :
    ∃ τ : F.JointChoiceResolution, τ.choice h = none ∧
      ∀ u, u.val < h.val → F.AgreesAt σ.toAssignment τ.toAssignment u := by
  classical
  let seed := F.put σ.toAssignment h none (σ.orientation h) (σ.undefinedValue h)
  let lock (v : Fin n) := v.val ≤ h.val
  let b := F.completion seed lock
  have ha (u : Fin n) (hu : u.val < h.val) : F.AgreesAt σ.toAssignment b u := by
    have hn : h ≠ u := fun heq => by rw [← heq] at hu; omega
    obtain ⟨h₁, h₂, h₃⟩ := F.put_other (a := σ.toAssignment)
      (c := none) (r := σ.orientation h) (d := σ.undefinedValue h) hn
    obtain ⟨e₁, e₂, e₃⟩ := F.completion_locked (seed := seed) (locked := lock) (Nat.le_of_lt hu)
    exact ⟨h₁.trans e₁, h₂.trans e₂, h₃.trans e₃⟩
  have hch : b.choice h = none :=
    (F.completion_locked (seed := seed) (locked := lock) (Nat.le_refl _)).1.symm.trans F.put_at.1
  have hv (u : Fin n) : F.allows b u (b.choice u) := by
    by_cases hu : u.val < h.val
    · rw [← (ha u hu).1]
      exact (F.allows_prefix (fun s hs => ha s (Nat.lt_trans hs hu))).mp (σ.valid u)
    · by_cases hEq : u = h
      · subst u
        rw [hch]
        apply (F.allows_prefix (a := σ.toAssignment) (b := b) ha).mp
        simp only [Framework.allows, hh, Hub.All, he, Option.elim_some]
        exact Or.inr hout
      · have hn : ¬ lock u := by
          have ht : u.val ≠ h.val := fun h => hEq (Fin.ext h)
          change ¬ u.val ≤ h.val
          omega
        exact F.completion_open hn
  exact ⟨⟨b, hv⟩, hch, ha⟩

private theorem hub_incoming_is_tree (hF : WellFormed F) {h : Fin n}
    {hub : HubNode F.arity h} (hh : F.node h = .hub hub) {p : Prior h}
    (hp : p ∈ (F.node h).incoming) : ∃ t : TreeNode F.arity p.val, F.node p.val = .tree t := by
  obtain ⟨idx, hidx⟩ := List.get_of_mem hp
  have hc := hF.crosses h idx
  have hhub : F.isHub h = true := by simp [Framework.isHub, hh, Node.isHub]
  have htail : F.tail idx = p.val := congrArg Subtype.val hidx
  rw [hhub, htail] at hc
  cases ht : F.node p.val with
  | tree t => exact ⟨t, rfl⟩
  | hub _ => simp [Framework.isHub, ht, Node.isHub] at hc

private noncomputable def rootArgument (hF : WellFormed F) {h : Fin n}
    {hub : HubNode F.arity h} (hh : F.node h = .hub hub) {p : Prior h}
    (hp : p ∈ (F.node h).incoming) : F.Argument := by
  classical
  let t := Classical.choose (hub_incoming_is_tree hF hh hp)
  have ht : F.node p.val = .tree t := Classical.choose_spec (hub_incoming_is_tree hF hh hp)
  have hloc := hF.localRules p.val
  unfold Framework.LocalWellFormed at hloc
  rw [ht] at hloc
  refine ⟨p.val, t, ht, t.tree.root, ?_⟩
  rw [hloc.2.2.2]
  decide

private theorem resLabel_rootArgument (hF : WellFormed F) {h : Fin n}
    {hub : HubNode F.arity h} (hh : F.node h = .hub hub) {p : Prior h}
    (hp : p ∈ (F.node h).incoming) (σ : F.JointChoiceResolution) :
    F.resLabel σ (rootArgument hF hh hp) = F.resolvedAt σ.toAssignment p.val 0 := rfl

private theorem option_mem_incoming {h : Fin n} {hub : HubNode F.arity h}
    (hh : F.node h = .hub hub) (y : Fin (F.arity h)) :
    hub.options y ∈ (F.node h).incoming := by
  rw [hh]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨y, List.mem_finRange _, rfl⟩)

private theorem exhaustive_mem_incoming {h : Fin n} {hub : HubNode F.arity h}
    (hh : F.node h = .hub hub) {e : Prior h} (he : hub.exhaustive = some e) :
    e ∈ (F.node h).incoming := by
  rw [hh]
  exact List.mem_append_right _ (by simp [he])

private theorem conditioned_eq_in_iff (hF : WellFormed F) {K : F.HubSet}
    (hK : IsConditioningSet F K) (u : F.Argument) :
    F.conditionedLabel K u = .in_ ↔ ∀ σ : F.JointChoiceResolution, F.resLabel σ u = true := by
  constructor
  · intro h σ
    cases hb : F.resLabel σ u with
    | true => rfl
    | false =>
      have hin := (theorem2_exact hF hK u false).mpr ⟨σ, hb⟩
      rw [h] at hin
      cases hin
  · intro h
    cases hl : F.conditionedLabel K u with
    | in_ => rfl
    | out =>
      obtain ⟨σ, hσ⟩ := (theorem2_exact hF hK u false).mp (by rw [hl]; rfl)
      have := h σ
      rw [hσ] at this
      cases this
    | undec =>
      obtain ⟨σ, hσ⟩ := (theorem2_exact hF hK u false).mp (by rw [hl]; trivial)
      have := h σ
      rw [hσ] at this
      cases this

private theorem conditioned_eq_out_iff (hF : WellFormed F) {K : F.HubSet}
    (hK : IsConditioningSet F K) (u : F.Argument) :
    F.conditionedLabel K u = .out ↔ ∀ σ : F.JointChoiceResolution, F.resLabel σ u = false := by
  constructor
  · intro h σ
    cases hb : F.resLabel σ u with
    | false => rfl
    | true =>
      have hin := (theorem2_exact hF hK u true).mpr ⟨σ, hb⟩
      rw [h] at hin
      cases hin
  · intro h
    cases hl : F.conditionedLabel K u with
    | out => rfl
    | in_ =>
      obtain ⟨σ, hσ⟩ := (theorem2_exact hF hK u true).mp (by rw [hl]; rfl)
      have := h σ
      rw [hσ] at this
      cases this
    | undec =>
      obtain ⟨σ, hσ⟩ := (theorem2_exact hF hK u true).mp (by rw [hl]; trivial)
      have := h σ
      rw [hσ] at this
      cases this

private theorem resLabel_eq_resolvedAt (σ : F.JointChoiceResolution) (u : F.Argument) :
    F.resLabel σ u = F.resolvedAt σ.toAssignment u.vertex u.index.val := rfl

end Clique

/-- The `Ex(H)`-guarded hub-committed display label computed from `conditionedLabel K`.
For non-options it coincides with `conditionedLabel K`; for an option `x` of hub `h` it is
`out` when `x` is internally `out`, `in` when `x` is the unique non-`out` clean option and
exhaustiveness holds, and `undec` otherwise. -/
noncomputable def displayLabel {n : Nat} (F : Framework n) (hF : WellFormed F)
    (K : F.HubSet) (u : F.Argument) : Label :=
  @ite _ (Clique.IsOption F u.vertex u.index.val) (Classical.propDecidable _)
    (scepticalLabel
      (∃ (h : Fin n) (hub : HubNode F.arity h) (hh : F.node h = .hub hub) (x : Fin (F.arity h)),
        (hub.options x).val = u.vertex ∧
        F.conditionedLabel K u = .in_ ∧
        (∀ e (he : hub.exhaustive = some e),
          F.conditionedLabel K (Clique.rootArgument hF hh (Clique.exhaustive_mem_incoming hh he)) = .in_) ∧
        (∀ y : Fin (F.arity h), y ≠ x →
          F.conditionedLabel K (Clique.rootArgument hF hh (Clique.option_mem_incoming hh y)) = .out))
      (F.conditionedLabel K u = .out))
    (F.conditionedLabel K u)

/-- Corollary 2: For any conditioning set `K`, the `Ex(H)`-guarded display rule on
`conditionedLabel K` recovers exact three-valued sceptical selection for every option. -/
theorem display_exact_selection {n : Nat} {F : Framework n} (hF : WellFormed F)
    {K : F.HubSet} (hK : IsConditioningSet F K) (u : F.Argument)
    {h : Fin n} {x : Fin (F.arity h)} (hr : u.index.val = 0) (hx : Clique.OptionOf F u.vertex h x) :
    (displayLabel F hF K u = .in_ ↔ ∀ σ : F.JointChoiceResolution, σ.choice h = some x) ∧
    (displayLabel F hF K u = .out ↔ ∀ σ : F.JointChoiceResolution, σ.choice h ≠ some x) := by
  have hop : Clique.IsOption F u.vertex u.index.val := ⟨hr, h, x, hx⟩
  obtain ⟨hub, hh, heq⟩ := hx
  have hOut : F.conditionedLabel K u = .out ↔ ∀ σ : F.JointChoiceResolution, σ.choice h ≠ some x := by
    rw [Clique.conditioned_eq_out_iff hF hK]
    constructor
    · intro hall σ hch
      have hin := Clique.selected_internally_in ⟨hub, hh, heq⟩ hch
      have hf := hall σ
      rw [Clique.resLabel_eq_resolvedAt, hr] at hf
      rw [hf] at hin
      cases hin
    · intro hall σ
      cases hb : F.resLabel σ u with
      | false => rfl
      | true =>
        have ht : F.resolvedAt σ.toAssignment u.vertex 0 = true := by
          rwa [Clique.resLabel_eq_resolvedAt, hr] at hb
        obtain ⟨τ, hτ, _⟩ := Clique.switch_to_option σ ⟨hub, hh, heq⟩ ht
        exact absurd hτ (hall τ)
  have hIn : (∃ (h' : Fin n) (hub' : HubNode F.arity h') (hh' : F.node h' = .hub hub')
      (x' : Fin (F.arity h')),
      (hub'.options x').val = u.vertex ∧
      F.conditionedLabel K u = .in_ ∧
      (∀ e (he : hub'.exhaustive = some e),
        F.conditionedLabel K (Clique.rootArgument hF hh' (Clique.exhaustive_mem_incoming hh' he)) = .in_) ∧
      (∀ y : Fin (F.arity h'), y ≠ x' →
        F.conditionedLabel K (Clique.rootArgument hF hh' (Clique.option_mem_incoming hh' y)) = .out)) ↔
      ∀ σ : F.JointChoiceResolution, σ.choice h = some x := by
    constructor
    · rintro ⟨h', hub', hh', x', heq', huIn, heIn, hyOut⟩ σ
      obtain ⟨rfl, rfl⟩ := Clique.option_unique hF ⟨hub, hh, heq⟩ ⟨hub', hh', heq'⟩
      have hhubEq : hub' = hub := by rw [hh] at hh'; cases hh'; rfl
      cases hhubEq
      have huT : F.resolvedAt σ.toAssignment (hub.options x).val 0 = true := by
        have := (Clique.conditioned_eq_in_iff hF hK u).mp huIn σ
        rwa [Clique.resLabel_eq_resolvedAt, hr, ← heq] at this
      have hval := σ.valid h
      simp only [Framework.allows, hh, Hub.All] at hval
      cases hch : σ.choice h with
      | none =>
        rw [hch] at hval
        dsimp only at hval
        rcases hval with hno | heps
        · have hx0 := hno x
          rw [huT] at hx0
          cases hx0
        · cases hex : hub.exhaustive with
          | none => simp [hex] at heps
          | some e =>
            simp only [hex, Option.elim_some] at heps
            have heT := (Clique.conditioned_eq_in_iff hF hK _).mp (heIn e hex) σ
            rw [Clique.resLabel_rootArgument] at heT
            rw [heT] at heps
            cases heps
      | some y =>
        rw [hch] at hval
        dsimp only at hval
        by_cases hyx : y = x
        · exact congrArg some hyx
        · have hyF := (Clique.conditioned_eq_out_iff hF hK _).mp (hyOut y hyx) σ
          rw [Clique.resLabel_rootArgument] at hyF
          rw [hyF] at hval
          cases hval
    · intro hall
      refine ⟨h, hub, hh, x, heq, ?_, ?_, ?_⟩
      · rw [Clique.conditioned_eq_in_iff hF hK]
        intro σ
        rw [Clique.resLabel_eq_resolvedAt, hr]
        exact Clique.selected_internally_in ⟨hub, hh, heq⟩ (hall σ)
      · intro e he
        rw [Clique.conditioned_eq_in_iff hF hK]
        intro σ
        rw [Clique.resLabel_rootArgument]
        cases hb : F.resolvedAt σ.toAssignment e.val 0 with
        | true => rfl
        | false =>
          obtain ⟨τ, hτ, _⟩ := Clique.switch_to_none σ hh he hb
          have := hall τ
          rw [hτ] at this
          cases this
      · intro y hyx
        rw [Clique.conditioned_eq_out_iff hF hK]
        intro σ
        rw [Clique.resLabel_rootArgument]
        cases hb : F.resolvedAt σ.toAssignment (hub.options y).val 0 with
        | false => rfl
        | true =>
          obtain ⟨τ, hτ, _⟩ := Clique.switch_to_option σ ⟨hub, hh, rfl⟩ hb
          have := hall τ
          rw [hτ] at this
          exact absurd (Option.some.inj this) hyx
  have hNotBoth : ¬ ((∀ σ : F.JointChoiceResolution, σ.choice h = some x) ∧
      (∀ σ : F.JointChoiceResolution, σ.choice h ≠ some x)) := by
    rintro ⟨h1, h2⟩
    obtain ⟨σ⟩ := F.resolution_exists
    exact h2 σ (h1 σ)
  have hdisp : displayLabel F hF K u =
      scepticalLabel (∀ σ : F.JointChoiceResolution, σ.choice h = some x)
        (∀ σ : F.JointChoiceResolution, σ.choice h ≠ some x) := by
    unfold displayLabel
    rw [ite_eq_left hop, propext hIn, propext hOut]
  rw [hdisp]
  unfold scepticalLabel
  constructor
  · by_cases hi : ∀ σ : F.JointChoiceResolution, σ.choice h = some x
    · rw [ite_eq_left hi]; exact ⟨fun _ => hi, fun _ => rfl⟩
    · rw [ite_eq_right hi]
      by_cases ho : ∀ σ : F.JointChoiceResolution, σ.choice h ≠ some x
      · rw [ite_eq_left ho]; exact ⟨fun h => (nomatch h), fun h => absurd h hi⟩
      · rw [ite_eq_right ho]; exact ⟨fun h => (nomatch h), fun h => absurd h hi⟩
  · by_cases hi : ∀ σ : F.JointChoiceResolution, σ.choice h = some x
    · have ho : ¬ ∀ σ : F.JointChoiceResolution, σ.choice h ≠ some x := fun h => hNotBoth ⟨hi, h⟩
      rw [ite_eq_left hi]; exact ⟨fun h => (nomatch h), fun h => absurd h ho⟩
    · rw [ite_eq_right hi]
      by_cases ho : ∀ σ : F.JointChoiceResolution, σ.choice h ≠ some x
      · rw [ite_eq_left ho]; exact ⟨fun _ => ho, fun _ => rfl⟩
      · rw [ite_eq_right ho]; exact ⟨fun h => (nomatch h), fun h => absurd h ho⟩

/-- Theorems 2 and 3 combined for EVERY original argument (both options and non-options):
evaluating `displayLabel` from any conditioning set `K` (in particular `minConditioningSet F`
or `emptySet` when read-once) computes the exact three-valued sceptical preferred label in
`cliqueEncode F`. -/
theorem theorem3_conditioned_all_arguments {n : Nat} {F : Framework n}
    (hF : WellFormed F) (hE : Clique.UnattackedExhaustiveness F) (hB : Clique.BooleanGates F)
    {K : F.HubSet} (hK : IsConditioningSet F K) (u : F.Argument) :
    scepticalLabel (sceptPrefIn (cliqueEncode F) (Clique.original F u))
      (sceptPrefOut (cliqueEncode F) (Clique.original F u)) =
    displayLabel F hF K u := by
  rw [theorem3_three_valued hF hE hB u]
  by_cases hop : Clique.IsOption F u.vertex u.index.val
  · obtain ⟨hr, h, x, hx⟩ := hop
    obtain ⟨hi, ho⟩ := display_exact_selection hF hK u hr hx
    have hRes : (∀ σ : F.JointChoiceResolution, Clique.ResolutionIn F σ u) ↔
        (∀ σ : F.JointChoiceResolution, σ.choice h = some x) :=
      forall_congr' fun σ => Clique.resolution_option hF hr hx
    have hResN : (∀ σ : F.JointChoiceResolution, ¬ Clique.ResolutionIn F σ u) ↔
        (∀ σ : F.JointChoiceResolution, σ.choice h ≠ some x) :=
      forall_congr' fun σ => not_congr (Clique.resolution_option hF hr hx)
    rw [propext hRes, propext hResN]
    unfold scepticalLabel
    cases hd : displayLabel F hF K u with
    | in_ =>
      rw [ite_eq_left (hi.mp hd)]
    | out =>
      have h2 := ho.mp hd
      have h1 : ¬ ∀ σ : F.JointChoiceResolution, σ.choice h = some x := fun h' => by
        have := hi.mpr h'; rw [hd] at this; cases this
      rw [ite_eq_right h1, ite_eq_left h2]
    | undec =>
      have h1 : ¬ ∀ σ : F.JointChoiceResolution, σ.choice h = some x := fun h' => by
        have := hi.mpr h'; rw [hd] at this; cases this
      have h2 : ¬ ∀ σ : F.JointChoiceResolution, σ.choice h ≠ some x := fun h' => by
        have := ho.mpr h'; rw [hd] at this; cases this
      rw [ite_eq_right h1, ite_eq_right h2]
  · unfold displayLabel
    rw [ite_eq_right hop]
    have hIn : (∀ σ : F.JointChoiceResolution, Clique.ResolutionIn F σ u) ↔
        F.conditionedLabel K u = .in_ := by
      rw [Clique.conditioned_eq_in_iff hF hK]
      exact forall_congr' fun σ => Clique.resolution_ordinary hop
    have hOut : (∀ σ : F.JointChoiceResolution, ¬ Clique.ResolutionIn F σ u) ↔
        F.conditionedLabel K u = .out := by
      rw [Clique.conditioned_eq_out_iff hF hK]
      exact forall_congr' fun σ => by
        rw [Clique.resolution_ordinary hop, Bool.eq_false_iff]
    rw [propext hIn, propext hOut]
    unfold scepticalLabel
    cases hc : F.conditionedLabel K u with
    | in_ => rw [ite_eq_left rfl]
    | out =>
      rw [ite_eq_right (fun h => by cases h), ite_eq_left rfl]
    | undec =>
      rw [ite_eq_right (fun h => by cases h), ite_eq_right (fun h => by cases h)]

theorem theorem3_minConditioningSet_all_arguments {n : Nat} {F : Framework n}
    (hF : WellFormed F) (hE : Clique.UnattackedExhaustiveness F) (hB : Clique.BooleanGates F)
    (u : F.Argument) :
    scepticalLabel (sceptPrefIn (cliqueEncode F) (Clique.original F u))
      (sceptPrefOut (cliqueEncode F) (Clique.original F u)) =
    displayLabel F hF (minConditioningSet F) u :=
  theorem3_conditioned_all_arguments hF hE hB (minConditioningSet_is_conditioning_set hF) u

end Decaf

