import Decaf.Conditioning

namespace Decaf

open Label

namespace Framework

variable {n : Nat} (F : Framework n)

def AgreesAt (a b : F.Assignment) (v : F.Vertex) : Prop :=
  a.choice v = b.choice v ∧ a.orientation v = b.orientation v ∧
    a.undefinedValue v = b.undefinedValue v

def AncestorClosed (K : F.HubSet) (Z : F.HubSet) : Prop :=
  ∀ e : F.Wire, Z e.head → ¬ F.fixed K e.source → Z e.source

def ConsistentOn (Z : F.HubSet) (a : F.Assignment) : Prop :=
  ∀ v, Z v → F.allows a v (a.choice v)

theorem incoming_wire {v : F.Vertex} {s : Prior v} (h : s ∈ F.incoming v) :
    ∃ e : F.Wire, e.head = v ∧ e.source = s.val := by
  obtain ⟨i, hi⟩ := List.get_of_mem h
  exact ⟨⟨v, i⟩, rfl, congrArg Subtype.val hi⟩

theorem tree_incoming {v : F.Vertex} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) {p : t.tree.Input} {s : Prior v}
    (h : s ∈ (t.feed p).sources) : s ∈ F.incoming v := by
  simp only [incoming, hv, Node.incoming, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨p, h⟩

theorem option_incoming {v : F.Vertex} {h : HubNode F.arity v}
    (hv : F.node v = .hub h) (x : Fin (F.arity v)) : h.options x ∈ F.incoming v := by
  simp [incoming, hv, Node.incoming]

theorem exhaustive_incoming {v : F.Vertex} {h : HubNode F.arity v}
    (hv : F.node v = .hub h) {s : Prior v} (hs : h.exhaustive = some s) : s ∈ F.incoming v := by
  simp [incoming, hv, Node.incoming, hs]

theorem incoming_tree (hF : WellFormed F) {v : F.Vertex} (hv : F.isHub v = true)
    {p : Prior v} (hp : p ∈ F.incoming v) : F.isHub p.val = false := by
  obtain ⟨e, he, hs⟩ := F.incoming_wire hp
  have hh := hF.crosses e.head e.index
  change F.isHub e.source = !F.isHub e.head at hh
  simpa only [he, hs, hv, Bool.not_true] using hh

theorem resolveFeed_congr {v : F.Vertex} (p : Feed F.arity v)
    {c d : (s : Prior v) → Choice (F.arity s.val)} {u u' : Nat → Bool}
    (hc : ∀ s ∈ p.sources, c s = d s) (hu : u = u') :
    F.resolveFeed p c u = F.resolveFeed p d u' := by
  subst u'
  cases p with
  | emitter s => simp [resolveFeed, hc s (by simp [Feed.sources])]
  | hubGate q s ss beta =>
    simp only [resolveFeed, hc s (by simp [Feed.sources])]
    congr 1
    apply HubTemplate.eval_congr_choice
    intro x _
    cases h : beta x with
    | constant b => rfl
    | undefined => rfl
    | emitter j =>
      change F.resolvedEmitter (ss.get j).val (c (ss.get j)) =
        F.resolvedEmitter (ss.get j).val (d (ss.get j))
      rw [hc (ss.get j) (List.mem_cons_of_mem _ (List.get_mem _ _))]
  | dependencyGate g =>
    simp only [resolveFeed]
    congr 1
    apply g.eval_congr
    intro s hs
    rw [hc s hs]

theorem resolvedAt_congr {a b : F.Assignment} {v : F.Vertex}
    (hr : a.orientation v = b.orientation v)
    (hu : a.undefinedValue v = b.undefinedValue v)
    (hc : ∀ s ∈ F.incoming v, a.choice s.val = b.choice s.val) (idx : Nat) :
    F.resolvedAt a v idx = F.resolvedAt b v idx := by
  cases hv : F.node v with
  | hub => simp [resolvedAt, hv]
  | tree t =>
    by_cases hi : idx < t.tree.size
    · rw [F.resolvedAt_tree a hv ⟨idx, hi⟩, F.resolvedAt_tree b hv ⟨idx, hi⟩, hr]
      congr 1
      funext p
      exact F.resolveFeed_congr (t.feed p) (fun s hs => hc s (F.tree_incoming hv hs))
        (congrFun hu p.val)
    · simp [resolvedAt, hv, hi]

theorem allows_congr {a b : F.Assignment} {v : F.Vertex} {c : Choice (F.arity v)}
    (h : ∀ s ∈ F.incoming v, F.resolvedAt a s.val 0 = F.resolvedAt b s.val 0) :
    F.allows a v c ↔ F.allows b v c := by
  cases hv : F.node v with
  | tree => simp [allows, hv]
  | hub hub =>
    have hs : (fun x => F.resolvedAt a (hub.options x).val 0) =
        (fun x => F.resolvedAt b (hub.options x).val 0) :=
      funext (fun x => h _ (F.option_incoming hv x))
    simp only [allows, hv, hs]
    cases he : hub.exhaustive with
    | none => rfl
    | some e =>
      change Hub.All _ (F.resolvedAt a e.val 0) c ↔ Hub.All _ (F.resolvedAt b e.val 0) c
      rw [h e (F.exhaustive_incoming hv he)]

theorem allows_nonempty (a : F.Assignment) (v : F.Vertex) : ∃ c, F.allows a v c := by
  cases he : F.node v with
  | hub h =>
    simpa only [allows, he] using (Hub.all_nonempty
      (fun x => F.resolvedAt a (h.options x).val 0)
      (h.exhaustive.elim true (fun e => F.resolvedAt a e.val 0)))
  | tree => exact ⟨none, by simp [allows, he]⟩

theorem allows_prefix {a b : F.Assignment} {v : F.Vertex} {c : Choice (F.arity v)}
    (h : ∀ s, s.val < v.val → F.AgreesAt a b s) :
    F.allows a v c ↔ F.allows b v c := by
  apply F.allows_congr
  intro s _
  obtain ⟨_, hr, hu⟩ := h s.val s.property
  exact F.resolvedAt_congr hr hu (fun t _ => (h t.val (Nat.lt_trans t.property s.property)).1) 0

theorem Up_closed {K : F.HubSet} {v : F.Vertex} : F.AncestorClosed K (F.Up K v) := by
  rintro e ⟨hh, p, hp⟩ hs
  exact ⟨hs, e :: p, .cons e rfl (fun h => hs (Or.inr h)) (fun h => hs (Or.inl h)) hp⟩

theorem Up_refl {K : F.HubSet} {v : F.Vertex} (hv : ¬ F.fixed K v) : F.Up K v v :=
  ⟨hv, [], .empty (fun h => hv (Or.inr h))⟩

theorem Up_subset {K : F.HubSet} {v : F.Vertex} {e : F.Wire}
    (he : e.head = v) (hv : ¬ F.D0 v) (hs : ¬ F.fixed K e.source) :
    ∀ u, F.Up K e.source u → F.Up K v u := by
  rintro u ⟨hu, p, hp⟩
  exact ⟨hu, p ++ [e], hp.join (he ▸ Path.step e
    (fun h => hs (Or.inr h)) (fun h => hs (Or.inl h)) (he.symm ▸ hv))⟩

end Framework
end Decaf

namespace Decaf

open Label

namespace Framework

variable {n : Nat} (F : Framework n)

def FixedOK (K : F.HubSet) (w : F.World) (a : F.Assignment) : Prop :=
  ∀ v, F.fixed K v → a.choice v ∈ F.readChoices K w v

theorem read_nonempty {K : F.HubSet} {w : F.World} {v : F.Vertex}
    (hv : F.isHub v = true) : ∃ c, c ∈ F.readChoices K w v := by
  classical
  by_cases hk : K v
  · exact ⟨w v, by simp [readChoices, hk]⟩
  · simpa [readChoices, hk] using F.runChoices_nonempty (K := K) (w := w) hv

theorem fixed_choice_unique (hF : WellFormed F) {K : F.HubSet} {w : F.World}
    (hw : F.admissibleWorld K w) {v : F.Vertex} (hv : F.fixed K v) {c d}
    (hc : c ∈ F.readChoices K w v) (hd : d ∈ F.readChoices K w v) : c = d := by
  classical
  by_cases hk : K v
  · simp [readChoices, hk] at hc hd
    exact hc.trans hd.symm
  · obtain ⟨_, e, he⟩ := hv.resolve_left hk
    have h := (F.run_refines_at hF K w hw v).1
    have hc' := h c (by simpa [readChoices, hk] using hc)
    have hd' := h d (by simpa [readChoices, hk] using hd)
    rw [he] at hc' hd'
    exact (List.mem_singleton.mp hc').trans (List.mem_singleton.mp hd').symm

noncomputable def blank (K : F.HubSet) (w : F.World)
    (hK : ∀ v, K v → F.isHub v = true) : F.Assignment where
  choice v := @dite _ (F.fixed K v) (Classical.propDecidable _)
    (fun h => Classical.choose (F.read_nonempty (K := K) (w := w) (F.fixed_hub hK h)))
    (fun _ => none)
  orientation _ _ := false
  undefinedValue _ _ _ := false

theorem blank_fixed {K : F.HubSet} {w : F.World} (hK : ∀ v, K v → F.isHub v = true) :
    F.FixedOK K w (F.blank K w hK) := by
  intro v hv
  simpa only [blank, dite_eq_left hv] using
    Classical.choose_spec (F.read_nonempty (K := K) (w := w) (F.fixed_hub hK hv))

theorem read_agrees (hF : WellFormed F) {K : F.HubSet} {w : F.World}
    (hw : F.admissibleWorld K w) {Z : F.HubSet} (hZ : F.AncestorClosed K Z)
    {a b : F.Assignment} (ha : F.FixedOK K w a) (hb : F.FixedOK K w b)
    (hab : ∀ s, Z s → F.AgreesAt a b s) {v : F.Vertex} (hv : Z v) (idx : Nat) :
    F.resolvedAt a v idx = F.resolvedAt b v idx := by
  obtain ⟨_, hr, hu⟩ := hab v hv
  apply F.resolvedAt_congr hr hu
  intro s hs
  by_cases hf : F.fixed K s.val
  · exact F.fixed_choice_unique hF hw hf (ha s.val hf) (hb s.val hf)
  · obtain ⟨e, he, he'⟩ := F.incoming_wire hs
    have hp := hZ e (he.symm ▸ hv) (he'.symm ▸ hf)
    exact (hab s.val (he' ▸ hp)).1

theorem allows_agrees (hF : WellFormed F) {K : F.HubSet} {w : F.World}
    (hK : ∀ v, K v → F.isHub v = true)
    (hw : F.admissibleWorld K w) {Z : F.HubSet} (hZ : F.AncestorClosed K Z)
    {a b : F.Assignment} (ha : F.FixedOK K w a) (hb : F.FixedOK K w b)
    (hab : ∀ s, Z s → F.AgreesAt a b s) {v : F.Vertex}
    (hv : ∀ e : F.Wire, e.head = v → ¬ F.fixed K e.source → Z e.source)
    {c : Choice (F.arity v)} : F.allows a v c ↔ F.allows b v c := by
  cases hh : F.isHub v with
  | false =>
    cases he : F.node v with
    | tree => simp [allows, he]
    | hub => simp [isHub, he, Node.isHub] at hh
  | true =>
    apply F.allows_congr
    intro s hs
    have ht := F.incoming_tree hF hh hs
    have hn : ¬ F.fixed K s.val := fun hp => Bool.noConfusion (ht.symm.trans (F.fixed_hub hK hp))
    obtain ⟨e, he, he'⟩ := F.incoming_wire hs
    exact F.read_agrees hF hw hZ ha hb hab (he' ▸ hv e he (he'.symm ▸ hn)) 0

/-- Disjoint regions can share a fixed boundary. Choosing the local values
from their unique owner preserves the assignments on every region. -/
theorem combine_disjoint {I : Type} (Z : I → F.HubSet)
    (a : I → F.Assignment) (base : F.Assignment)
    (hd : ∀ i j v, Z i v → Z j v → i = j) :
    ∃ b : F.Assignment, (∀ i v, Z i v → F.AgreesAt (a i) b v) ∧
      (∀ v, (∀ i, ¬ Z i v) → F.AgreesAt base b v) := by
  classical
  let atVertex (v : F.Vertex) := if h : ∃ i, Z i v then a (Classical.choose h) else base
  have ha (i) (v) (h : Z i v) : atVertex v = a i := by
    have he : ∃ j, Z j v := ⟨i, h⟩
    simp [atVertex, he, hd _ _ _ (Classical.choose_spec he) h]
  let b : F.Assignment :=
    ⟨fun v => (atVertex v).choice v, fun v => (atVertex v).orientation v,
      fun v => (atVertex v).undefinedValue v⟩
  refine ⟨b, ?_, ?_⟩
  · intro i v hv
    simp [AgreesAt, b, ha i v hv]
  · intro v hv
    have hn : ¬∃ i, Z i v := fun ⟨i, hi⟩ => hv i hi
    simp [AgreesAt, b, atVertex, hn]

theorem combine_consistent (hF : WellFormed F) {K : F.HubSet} (hK : IsConditioningSet F K)
    {w : F.World} (hw : F.admissibleWorld K w) {I : Type} (Z : I → F.HubSet)
    (a : I → F.Assignment) (hd : ∀ i j v, Z i v → Z j v → i = j)
    (hz : ∀ i, F.AncestorClosed K (Z i))
    (ha : ∀ i, F.FixedOK K w (a i) ∧ F.ConsistentOn (Z i) (a i)) :
    ∃ b : F.Assignment, F.FixedOK K w b ∧
      (∀ i v, Z i v → F.AgreesAt (a i) b v) ∧
      (∀ i, F.ConsistentOn (Z i) b) := by
  classical
  obtain ⟨b, hb, hbase⟩ := F.combine_disjoint Z a (F.blank K w hK.hubOnly) hd
  have hf : F.FixedOK K w b := by
    intro v hv
    by_cases h : ∃ i, Z i v
    · obtain ⟨i, hi⟩ := h
      rw [← (hb i v hi).1]
      exact (ha i).1 v hv
    · rw [← (hbase v (fun i hi => h ⟨i, hi⟩)).1]
      exact F.blank_fixed hK.hubOnly v hv
  refine ⟨b, hf, hb, ?_⟩
  intro i v hv
  rw [← (hb i v hv).1]
  exact (F.allows_agrees hF hK.hubOnly hw (hz i) (ha i).1 hf (hb i)
    (fun e he hs => hz i e (he.symm ▸ hv) hs)).mp ((ha i).2 v hv)

end Framework

export Framework (combine_disjoint)

end Decaf

namespace Decaf

open Label

private noncomputable def writeValue {I : Type} {D : I → Type}
    (a : (i : I) → D i) (i : I) (x : D i) (j : I) : D j :=
  @dite _ (i = j) (Classical.propDecidable _) (fun h => h ▸ x) (fun _ => a j)

@[simp] private theorem writeValue_same {I : Type} {D : I → Type}
    (a : (i : I) → D i) (i : I) (x : D i) : writeValue a i x i = x := by
  simp [writeValue]

private theorem writeValue_other {I : Type} {D : I → Type}
    (a : (i : I) → D i) {i j : I} (x : D i) (h : i ≠ j) :
    writeValue a i x j = a j := by simp [writeValue, h]

namespace Framework

variable {n : Nat} (F : Framework n)

theorem emitter_achievable {v : F.Vertex} {cs : List (Choice (F.arity v))} (hne : cs ≠ [])
    {b} (hb : inGamma b (F.runEmitter v cs)) :
    ∃ c ∈ cs, F.resolvedEmitter v c = b := by
  obtain ⟨c, hc, s, hs, he⟩ := (HubTemplate.label_exact .all hne _ b).mp hb
  have h : s = F.emitterMap v := funext fun x => (inGamma_ofBool _ _).mp (hs x)
  exact ⟨c, hc, by simpa only [resolvedEmitter, h] using he⟩

theorem feed_achievable {v : F.Vertex} (p : Feed F.arity v)
    (cs : (s : Prior v) → List (Choice (F.arity s.val)))
    (hn : ∀ s ∈ p.sources, ∃ c, c ∈ cs s)
    (hp : p.sources.Pairwise (fun s t => s = t → ∀ c d, c ∈ cs s → d ∈ cs s → c = d))
    {b : Bool} (hb : inGamma b (F.runFeed p cs)) :
    ∃ (choices : (s : Prior v) → Choice (F.arity s.val)) (undef : Nat → Bool),
      (∀ s ∈ p.sources, choices s ∈ cs s) ∧ F.resolveFeed p choices undef = b := by
  classical
  let base (s : Prior v) := if h : s ∈ p.sources then Classical.choose (hn s h) else none
  have hbase (s : Prior v) (h : s ∈ p.sources) : base s ∈ cs s := by
    simpa only [base, dite_eq_left h] using Classical.choose_spec (hn s h)
  have nonnil (s : Prior v) (h : s ∈ p.sources) : cs s ≠ [] := fun he => by
    have hm := hbase s h
    simp [he] at hm
  have updated {s : Prior v} {c : Choice (F.arity s.val)}
      (hc : c ∈ cs s) (a : (s : Prior v) → Choice (F.arity s.val))
      (ha : ∀ t ∈ p.sources, a t ∈ cs t) :
      ∀ t ∈ p.sources, writeValue a s c t ∈ cs t := by
    intro t ht
    by_cases h : s = t
    · subst t
      simpa using hc
    · rw [writeValue_other a c h]
      exact ha t ht
  cases p with
  | emitter s =>
    obtain ⟨c, hc, he⟩ := F.emitter_achievable (nonnil s (by simp [Feed.sources]))
      ((HubTemplate.gamma_complement_right _ _).mp hb)
    refine ⟨writeValue base s c, fun _ => false, updated hc base hbase, ?_⟩
    simp [resolveFeed, he]
  | dependencyGate g =>
    obtain ⟨d, hd, he⟩ := (g.label_exact_on _ _).mp
      ((HubTemplate.gamma_complement_right _ _).mp hb)
    have hex (s : Prior v) (hs : s ∈ g.inputs.map Prod.snd) :=
      F.emitter_achievable (nonnil s hs) (hd s hs)
    let choices s := if h : s ∈ g.inputs.map Prod.snd then Classical.choose (hex s h) else none
    have hchoices (s : Prior v) (h : s ∈ g.inputs.map Prod.snd) :
        choices s ∈ cs s ∧ F.resolvedEmitter s.val (choices s) = d s := by
      simpa only [choices, dite_eq_left h] using Classical.choose_spec (hex s h)
    refine ⟨choices, fun _ => false, fun s hs => (hchoices s hs).1, ?_⟩
    simp [resolveFeed, g.eval_congr (fun s hs => (hchoices s hs).2), he]
  | hubGate q s ss beta =>
    have hm : s ∈ (Feed.hubGate q s ss beta).sources := by simp [Feed.sources]
    obtain ⟨c, hc, d, hd, he⟩ := (HubTemplate.label_exact q (nonnil s hm) _ (!b)).mp
      ((HubTemplate.gamma_complement_right _ _).mp hb)
    let a := writeValue base s c
    have ha := updated hc base hbase
    have hchoice : a s = c := writeValue_same _ _ _
    let undef (i : Nat) := if h : i < F.arity s.val then d ⟨i, h⟩ else false
    have hu (x : Fin (F.arity s.val)) : undef x.val = d x := by simp [undef, x.isLt]
    have keep (a' : (s : Prior v) → Choice (F.arity s.val)) (hs : a' s = c)
        (h : ∀ x, c = some x →
          (match beta x with
            | .constant b => b
            | .undefined => undef x.val
            | .emitter j => F.resolvedEmitter (ss.get j).val (a' (ss.get j))) = d x) :
        F.resolveFeed (.hubGate q s ss beta) a' undef = b := by
      change (!(q.eval (a' s) _)) = b
      rw [hs]
      exact (congrArg Bool.not ((HubTemplate.eval_congr_choice q c h).trans he)).trans
        (Bool.not_not b)
    cases hcase : c with
    | none =>
      exact ⟨a, undef, ha, keep a hchoice (fun _ h => by rw [hcase] at h; cases h)⟩
    | some x =>
      have hdx := hd x
      cases hx : beta x with
      | constant t =>
        refine ⟨a, undef, ha, keep a hchoice ?_⟩
        intro y hy
        rw [hcase] at hy
        have hxy := Option.some.inj hy
        subst y
        simp only [hx] at hdx ⊢
        exact ((inGamma_ofBool _ _).mp hdx).symm
      | undefined =>
        refine ⟨a, undef, ha, keep a hchoice ?_⟩
        intro y hy
        rw [hcase] at hy
        have hxy := Option.some.inj hy
        subst y
        simpa only [hx] using hu x
      | emitter j =>
        let t := ss.get j
        have ht : t ∈ ss := List.get_mem _ _
        have hts : t ∈ (Feed.hubGate q s ss beta).sources := List.mem_cons_of_mem _ ht
        have htarget : inGamma (d x) (F.runEmitter t.val (cs t)) := by simpa only [hx] using hdx
        obtain ⟨c', hc', he'⟩ := F.emitter_achievable (nonnil t hts) htarget
        let a' := writeValue a t c'
        have hmatch : a' s = c := by
          by_cases hs : t = s
          · have hpair := (List.pairwise_cons.mp hp).1 t ht hs.symm
            exact hpair _ _ (updated hc' a ha s hm) hc
          · exact (writeValue_other a c' hs).trans hchoice
        refine ⟨a', undef, updated hc' a ha, keep a' hmatch ?_⟩
        intro y hy
        rw [hcase] at hy
        have hxy := Option.some.inj hy
        subst y
        change (match beta x with
          | .constant b => b
          | .undefined => undef x.val
          | .emitter i => F.resolvedEmitter (ss.get i).val (a' (ss.get i))) = d x
        rw [hx]
        change F.resolvedEmitter t.val (writeValue a t c' t) = d x
        simpa using he'

theorem incoming_pairwise (hF : WellFormed F) {K : F.HubSet} (hK : IsConditioningSet F K)
    {v : F.Vertex} (hv : ¬ F.D0 v) :
    (F.incoming v).Pairwise (fun s t => s = t → F.fixed K s.val) := by
  classical
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij heq
  let e : F.Wire := ⟨v, ⟨i, hi⟩⟩
  let f : F.Wire := ⟨v, ⟨j, hj⟩⟩
  have hne : e ≠ f := fun h => by
    have hz := congrArg (fun w : F.Wire => w.index.val) h
    change i = j at hz
    omega
  have htail : e.source = f.source := congrArg Subtype.val heq
  apply Classical.byContradiction
  intro hs
  have ht : ¬ F.fixed K f.source := htail ▸ hs
  exact ((lemma_A5_independence hF hK hv).1 e f rfl rfl hne hs ht).1 htail

theorem tree_inputs_achievable (hF : WellFormed F) {K : F.HubSet} (hK : IsConditioningSet F K)
    {w : F.World} (hw : F.admissibleWorld K w) {v : F.Vertex} {t : TreeNode F.arity v}
    (hv : F.node v = .tree t) {j : t.tree.Input → Bool}
    (hj : ∀ p, inGamma (j p) (F.runFeed (t.feed p) (fun s => F.readChoices K w s.val))) :
    ∃ (choice : (s : Prior v) → Choice (F.arity s.val)) (undef : t.tree.Input → Nat → Bool),
      (∀ s ∈ F.incoming v, choice s ∈ F.readChoices K w s.val) ∧
      ∀ p, F.resolveFeed (t.feed p) choice (undef p) = j p := by
  classical
  have hnt : ¬ F.D0 v := by simp [D0, isHub, hv, Node.isHub]
  have hPair := F.incoming_pairwise hF hK hnt
  simp only [incoming, hv, Node.incoming, List.pairwise_flatMap] at hPair
  have hPort p := F.feed_achievable (t.feed p) (fun s => F.readChoices K w s.val)
    (fun s hs => F.read_nonempty (F.tree_source_hub hF hv p s hs))
    ((hPair.1 p (List.mem_finRange p)).imp fun h he _ _ hc hd =>
      F.fixed_choice_unique hF hw (h he) hc hd) (hj p)
  let select p := Classical.choose (hPort p)
  let undef p := Classical.choose (Classical.choose_spec (hPort p))
  have hsel p := Classical.choose_spec (Classical.choose_spec (hPort p))
  have hunique (p q : t.tree.Input) (s : Prior v) (hp : s ∈ (t.feed p).sources)
      (hq : s ∈ (t.feed q).sources) : select p s = select q s := by
    by_cases he : p = q
    · rw [he]
    · have mk (a b : t.tree.Input) (hab : a.val < b.val)
          (ha : s ∈ (t.feed a).sources) (hb : s ∈ (t.feed b).sources) : F.fixed K s.val := by
        have h' := List.pairwise_iff_getElem.mp hPair.2 a.val b.val
          (by simp) (by simp) hab
        have hh := by simpa only [List.getElem_finRange, Fin.eta] using h'
        exact hh s ha s hb rfl
      have hlt : p.val ≠ q.val := fun heq => he (Fin.ext heq)
      have hf : F.fixed K s.val := if h : p.val < q.val then mk p q h hp hq else mk q p (by omega) hq hp
      exact F.fixed_choice_unique hF hw hf ((hsel p).1 s hp) ((hsel q).1 s hq)
  let choice s := if h : ∃ p, s ∈ (t.feed p).sources then select (Classical.choose h) s else none
  have hc (p : t.tree.Input) (s : Prior v) (hs : s ∈ (t.feed p).sources) : choice s = select p s := by
    have h : ∃ q, s ∈ (t.feed q).sources := ⟨p, hs⟩
    simp only [choice, dite_eq_left h]
    exact hunique _ _ _ (Classical.choose_spec h) hs
  refine ⟨choice, undef, ?_, ?_⟩
  · intro s hs
    simp only [incoming, hv, Node.incoming, List.mem_flatMap, List.mem_finRange, true_and] at hs
    obtain ⟨p, hp⟩ := hs
    rw [hc p s hp]
    exact (hsel p).1 s hp
  · intro p
    exact (F.resolveFeed_congr (t.feed p) (hc p) rfl).trans (hsel p).2

end Framework
end Decaf

namespace Decaf

open Label

namespace Framework

variable {n : Nat} (F : Framework n)

abbrev Branch (K : F.HubSet) (v : F.Vertex) :=
  {e : F.Wire // e.head = v ∧ ¬ F.fixed K e.source}

def ProperUp (K : F.HubSet) (v u : F.Vertex) : Prop := F.Up K v u ∧ u ≠ v

theorem collect_branches (hF : WellFormed F) {K : F.HubSet} (hK : IsConditioningSet F K)
    {w : F.World} (hw : F.admissibleWorld K w) {v : F.Vertex} (hv : ¬ F.D0 v)
    (P : F.Branch K v → F.Assignment → Prop)
    (hex : ∀ e, ∃ a, F.FixedOK K w a ∧ F.ConsistentOn (F.Up K e.val.source) a ∧ P e a)
    (keep : ∀ e a b, F.FixedOK K w a → F.FixedOK K w b →
      (∀ u, F.Up K e.val.source u → F.AgreesAt a b u) → P e a → P e b) :
    ∃ a, F.FixedOK K w a ∧ F.ConsistentOn (F.ProperUp K v) a ∧ ∀ e, P e a := by
  classical
  let a e := Classical.choose (hex e)
  have ha e := Classical.choose_spec (hex e)
  have hdis (e f : F.Branch K v) (u) (he : F.Up K e.val.source u)
      (hf : F.Up K f.val.source u) : e = f := by
    by_cases h : e.val = f.val
    · exact Subtype.ext h
    · exact False.elim (((lemma_A5_independence hF hK hv).1 e.val f.val e.property.1 f.property.1
        h e.property.2 f.property.2).2 u he hf)
  obtain ⟨b, hf, hb, hcons⟩ := F.combine_consistent hF hK hw
    (fun e : F.Branch K v => F.Up K e.val.source) a hdis (fun _ => F.Up_closed)
    (fun e => ⟨(ha e).1, (ha e).2.1⟩)
  refine ⟨b, hf, ?_, fun e => keep e (a e) b (ha e).1 hf (hb e) (ha e).2.2⟩
  intro u hu
  obtain ⟨e, he, hs, hp⟩ := ((lemma_A5_independence hF hK hv).2 u).mp hu
  exact hcons ⟨e, he, hs⟩ u hp

noncomputable def put (a : F.Assignment) (v : F.Vertex) (c : Choice (F.arity v))
    (r : Nat → Bool) (d : Nat → Nat → Bool) : F.Assignment :=
  ⟨writeValue a.choice v c, writeValue a.orientation v r, writeValue a.undefinedValue v d⟩

theorem put_at {a : F.Assignment} {v : F.Vertex} {c : Choice (F.arity v)}
    {r : Nat → Bool} {d : Nat → Nat → Bool} :
    (F.put a v c r d).choice v = c ∧ (F.put a v c r d).orientation v = r ∧
      (F.put a v c r d).undefinedValue v = d := by
  simp [put]

theorem put_other {a : F.Assignment} {v u : F.Vertex} {c : Choice (F.arity v)}
    {r : Nat → Bool} {d : Nat → Nat → Bool} (h : v ≠ u) :
    F.AgreesAt a (F.put a v c r d) u := by
  simp only [AgreesAt, put]
  rw [writeValue_other _ _ h, writeValue_other _ _ h, writeValue_other _ _ h]
  exact ⟨rfl, rfl, rfl⟩

theorem put_fixed {a : F.Assignment} {K : F.HubSet} {w : F.World} {v : F.Vertex}
    (ha : F.FixedOK K w a) (hv : ¬ F.fixed K v) (c : Choice (F.arity v))
    (r : Nat → Bool) (d : Nat → Nat → Bool) : F.FixedOK K w (F.put a v c r d) := by
  intro u hu
  have he : v ≠ u := fun h => hv (h.symm ▸ hu)
  rw [← (F.put_other (c := c) (r := r) (d := d) he).1]
  exact ha u hu

theorem put_proper {a : F.Assignment} {K : F.HubSet} {v : F.Vertex}
    (ha : F.ConsistentOn (F.ProperUp K v) a) (c : Choice (F.arity v))
    (r : Nat → Bool) (d : Nat → Nat → Bool) :
    F.ConsistentOn (F.ProperUp K v) (F.put a v c r d) := by
  rintro u ⟨⟨hu, p, hp⟩, hne⟩
  have hl : u.val < v.val := Nat.lt_of_le_of_ne (hp.source_le) (fun h => hne (Fin.ext h))
  rw [← (F.put_other (c := c) (r := r) (d := d) hne.symm).1]
  exact (F.allows_prefix (fun s hs => F.put_other (fun he => by
    rw [← he] at hs
    omega))).mp (ha u ⟨⟨hu, p, hp⟩, hne⟩)

theorem hub_completion_values (hF : WellFormed F) {K : F.HubSet} (hK : IsConditioningSet F K)
    {w : F.World} {v : F.Vertex} {h : HubNode F.arity v} (hv : F.node v = .hub h)
    (hd : ¬ F.D0 v) {c : Choice (F.arity v)} (hc : c ∈ F.runChoices K w v) :
    ∃ d : Prior v → Bool,
      (∀ s ∈ F.incoming v, inGamma (d s) ((F.runAt K w s.val).label 0)) ∧
      Hub.All (fun x => d (h.options x)) (h.exhaustive.elim true d) c := by
  classical
  rw [F.runChoices_hub hv, Hub.mem_choices] at hc
  obtain ⟨values, b, hvalues, hb, hall⟩ := Hub.W_achievable hc
  have hHub : F.isHub v = true := by simp [isHub, hv, Node.isHub]
  have hp := F.incoming_pairwise hF hK hd
  simp only [incoming, hv, Node.incoming, List.pairwise_append, List.pairwise_map] at hp
  have hInjective {x y : Fin (F.arity v)} (he : h.options x = h.options y) : x = y := by
    apply Classical.byContradiction
    intro hn
    have hn' : x.val ≠ y.val := fun hh => hn (Fin.ext hh)
    have mk (x y : Fin (F.arity v)) (hxy : x.val < y.val) (he : h.options x = h.options y) :
        False := by
      have hr := List.pairwise_iff_getElem.mp hp.1 x.val y.val (by simp) (by simp) hxy
      have hfix : F.fixed K (h.options x).val := by
        apply (show h.options x = h.options y → F.fixed K (h.options x).val from
          by simpa using hr) he
      have htree := F.incoming_tree hF hHub (F.option_incoming hv x)
      rw [F.fixed_hub hK.hubOnly hfix] at htree
      contradiction
    exact if hl : x.val < y.val then mk x y hl he else mk y x (by omega) he.symm
  let d (s : Prior v) := if he : ∃ x, h.options x = s then values (Classical.choose he) else b
  have hopt (x : Fin (F.arity v)) : d (h.options x) = values x := by
    have he : ∃ y, h.options y = h.options x := ⟨x, rfl⟩
    simp [d, he, hInjective (Classical.choose_spec he)]
  have heps {s : Prior v} (he : h.exhaustive = some s) : d s = b := by
    have hn : ¬ ∃ x, h.options x = s := by
      rintro ⟨x, hx⟩
      have hin : h.options x ∈ (List.finRange (F.arity v)).map h.options :=
        List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩
      have hf := hp.2.2 (h.options x) hin s (by simp [he]) hx
      have ht := F.incoming_tree hF hHub (F.option_incoming hv x)
      rw [F.fixed_hub hK.hubOnly hf] at ht
      contradiction
    simp [d, hn]
  refine ⟨d, ?_, ?_⟩
  · intro s hs
    simp only [incoming, hv, Node.incoming, List.mem_append, List.mem_map, List.mem_finRange,
      true_and] at hs
    rcases hs with ⟨x, rfl⟩ | he
    · rw [hopt]
      exact hvalues x
    · cases hv' : h.exhaustive with
      | none => simp [hv'] at he
      | some e =>
        have he' : s = e := by simpa [hv'] using he
        subst s
        rw [heps hv']
        simpa [hv'] using hb
  · simp only [hopt]
    cases he : h.exhaustive with
    | none =>
      have ht : b = true := by simpa [he, inGamma] using hb
      simpa [he, ht] using hall
    | some e =>
      simpa [he, heps he] using hall

end Framework
end Decaf

namespace Decaf

open Label

namespace Framework

variable {n : Nat} (F : Framework n)

def HubRealization (K : F.HubSet) (w : F.World) (v : F.Vertex) : Prop :=
  ∀ c ∈ F.runChoices K w v, ∃ a : F.Assignment,
    F.FixedOK K w a ∧ F.ConsistentOn (F.Up K v) a ∧ F.allows a v c ∧
      (¬ F.fixed K v → a.choice v = c)

def TreeRealization (K : F.HubSet) (w : F.World) (v : F.Vertex) : Prop :=
  ∀ (t : TreeNode F.arity v), F.node v = .tree t →
    ∀ (j : t.tree.Input → Bool) (r : t.tree.Orientation),
      (∀ p, inGamma (j p) (F.runFeed (t.feed p) (fun s => F.readChoices K w s.val))) →
      ∃ a : F.Assignment, F.FixedOK K w a ∧ F.ConsistentOn (F.Up K v) a ∧
        F.resolvedInputs a t = j ∧ ∀ x : t.tree.Vertex, a.orientation v x.val = r x

theorem realize_tree_value {K : F.HubSet} {w : F.World} {v : F.Vertex}
    {t : TreeNode F.arity v} (ht : F.node v = .tree t)
    (hr : F.TreeRealization K w v) (x : t.tree.Vertex) (b : Bool)
    (hb : inGamma b ((F.runAt K w v).label x.val)) :
    ∃ a : F.Assignment, F.FixedOK K w a ∧ F.ConsistentOn (F.Up K v) a ∧
      F.resolvedAt a v x.val = b := by
  rw [F.runAt_tree ht] at hb
  obtain ⟨j, r, hj, hb⟩ := (lemma_A2_trees _ _ _ _).mp hb
  obtain ⟨a, hf, ha, hi, hor⟩ := hr t ht j r hj
  refine ⟨a, hf, ha, ?_⟩
  rw [F.resolvedAt_tree a ht, hi, funext hor, hb]

def wire_prior (e : F.Wire) : Prior e.head := ⟨e.source, F.tail_lt e.index⟩

theorem wire_prior_mem (e : F.Wire) : F.wire_prior e ∈ F.incoming e.head :=
  List.get_mem _ _

theorem tree_not_fixed {K : F.HubSet} (hK : IsConditioningSet F K)
    {v : F.Vertex} (hv : F.isHub v = false) : ¬ F.fixed K v :=
  fun h => Bool.noConfusion (hv.symm.trans (F.fixed_hub hK.hubOnly h))

end Framework

/-- Appendix A.6. An upstream region can realize any of its hub's surviving
choices, or independently prescribed Boolean inputs and strict orientations
in its reply tree. The hub clause also gives an allowing assignment at
a cut, before that cut's local choice is fixed. -/
theorem lemma_A6_local_achievability {n : Nat} {F : Framework n} (hF : WellFormed F)
    {K : F.HubSet} (hK : IsConditioningSet F K) {w : F.World}
    (hw : F.admissibleWorld K w) (v : F.Vertex) (hv : ¬ F.D0 v) :
    F.HubRealization K w v ∧ F.TreeRealization K w v := by
  classical
  cases he : F.node v with
  | hub h =>
    refine ⟨?_, fun _ ht => by rw [he] at ht; cases ht⟩
    intro c hc
    obtain ⟨d, hd, hAll⟩ := F.hub_completion_values hF hK he hv hc
    let s (e : F.Branch K v) : Prior v := ⟨e.val.source, by
      have h := F.tail_lt e.val.index
      change e.val.source.val < e.val.head.val at h
      rwa [e.property.1] at h⟩
    have hsrc (e : F.Branch K v) : (s e).val = e.val.source := rfl
    have hmem (e : F.Branch K v) : s e ∈ F.incoming v := by
      rcases e with ⟨e, he, _⟩
      cases he
      exact F.wire_prior_mem e
    let P (e : F.Branch K v) (a : F.Assignment) :=
      F.resolvedAt a e.val.source 0 = d (s e)
    have hex (e : F.Branch K v) : ∃ a : F.Assignment, F.FixedOK K w a ∧
        F.ConsistentOn (F.Up K e.val.source) a ∧ P e a := by
      have hHub : F.isHub v = true := by simp [Framework.isHub, he, Node.isHub]
      have hh := F.incoming_tree hF hHub (hmem e)
      rw [hsrc e] at hh
      have hs : ¬ F.D0 e.val.source := fun h => e.property.2 (Or.inr h)
      have hlt : e.val.source.val < v.val := by
        have h := F.tail_lt e.val.index
        change e.val.source.val < e.val.head.val at h
        rwa [e.property.1] at h
      have hi := (lemma_A6_local_achievability hF hK hw e.val.source hs).2
      cases ht : F.node e.val.source with
      | hub => simp [Framework.isHub, ht, Node.isHub] at hh
      | tree t =>
        have hb := hd (s e) (hmem e)
        rw [hsrc e] at hb
        exact F.realize_tree_value ht hi t.tree.root _ hb
    obtain ⟨a, ha, hvalid, hP⟩ := F.collect_branches hF hK hw hv P hex
      (fun e a b hf hf' hagree hp => by
        change F.resolvedAt b e.val.source 0 = d (s e)
        rw [← F.read_agrees hF hw F.Up_closed hf hf' hagree (F.Up_refl e.property.2)]
        exact hp)
    have hAllow : F.allows a v c := by
      have hHub : F.isHub v = true := by simp [Framework.isHub, he, Node.isHub]
      have hr (p : Prior v) (hp : p ∈ F.incoming v) : F.resolvedAt a p.val 0 = d p := by
        obtain ⟨e, he', hs⟩ := F.incoming_wire hp
        have ht := F.incoming_tree hF hHub hp
        have hf : ¬ F.fixed K e.source := fun h => by
          rw [← hs, F.fixed_hub hK.hubOnly h] at ht
          contradiction
        let br : F.Branch K v := ⟨e, he', hf⟩
        have hpr : s br = p := Subtype.ext ((hsrc br).trans hs)
        have h := hP br
        change F.resolvedAt a e.source 0 = d (s br) at h
        simpa only [hs, hpr] using h
      have ho : (fun x => F.resolvedAt a (h.options x).val 0) = fun x => d (h.options x) :=
        funext fun x => hr _ (F.option_incoming he x)
      simp only [Framework.allows, he, ho]
      cases hE : h.exhaustive with
      | none => simpa only [hE, Option.elim_none] using hAll
      | some e =>
        have hh := hr e (F.exhaustive_incoming he hE)
        simpa only [hE, Option.elim_some, hh] using hAll
    by_cases hf : F.fixed K v
    · exact ⟨a, ha, fun u hu => hvalid u ⟨hu, fun he => hu.1 (he.symm ▸ hf)⟩,
        hAllow, fun h => False.elim (h hf)⟩
    · let a' := F.put a v c (a.orientation v) (a.undefinedValue v)
      have hp : (a').choice v = c := F.put_at.1
      have hh := (F.allows_prefix (a := a) (b := a') (v := v) (c := c)
        (fun _ hl => F.put_other (fun h => by rw [← h] at hl; omega))).mp hAllow
      refine ⟨a', F.put_fixed ha hf _ _ _, ?_, hh, fun _ => hp⟩
      intro u hu
      by_cases he' : u = v
      · subst u
        rw [hp]
        exact hh
      · exact F.put_proper hvalid _ _ _ u ⟨hu, he'⟩
  | tree t =>
    refine ⟨fun c hc => False.elim ?_, ?_⟩
    · rw [Framework.runChoices, Framework.runAt, he] at hc
      cases hc
    · intro t' ht j r hj
      rw [he] at ht
      cases ht
      obtain ⟨choice, undef, hchoice, hinput⟩ := F.tree_inputs_achievable hF hK hw he hj
      let s (e : F.Branch K v) : Prior v := ⟨e.val.source, by
        have h := F.tail_lt e.val.index
        change e.val.source.val < e.val.head.val at h
        rwa [e.property.1] at h⟩
      have hsrc (e : F.Branch K v) : (s e).val = e.val.source := rfl
      have hmem (e : F.Branch K v) : s e ∈ F.incoming v := by
        rcases e with ⟨e, he, _⟩
        cases he
        exact F.wire_prior_mem e
      let want (e : F.Branch K v) : Choice (F.arity e.val.source) := choice (s e)
      let P (e : F.Branch K v) (a : F.Assignment) := a.choice e.val.source = want e
      have hex (e : F.Branch K v) : ∃ a : F.Assignment, F.FixedOK K w a ∧
          F.ConsistentOn (F.Up K e.val.source) a ∧ P e a := by
        have hh : want e ∈ F.readChoices K w e.val.source := by
          rcases e with ⟨e, he', hs⟩
          cases he'
          exact hchoice (F.wire_prior e) (F.wire_prior_mem e)
        have hk : ¬ K e.val.source := fun h => e.property.2 (Or.inl h)
        have hs : ¬ F.D0 e.val.source := fun h => e.property.2 (Or.inr h)
        have hlt : e.val.source.val < v.val := by
          have h := F.tail_lt e.val.index
          change e.val.source.val < e.val.head.val at h
          rwa [e.property.1] at h
        have hi := (lemma_A6_local_achievability hF hK hw e.val.source hs).1
        obtain ⟨a, haf, haa, _, hc⟩ := hi (want e) (by simpa [Framework.readChoices, hk] using hh)
        exact ⟨a, haf, haa, hc e.property.2⟩
      obtain ⟨a, ha, hav, hp⟩ := F.collect_branches hF hK hw hv P hex
        (fun e a b _ _ hagree h => ((hagree _ (F.Up_refl e.property.2)).1).symm.trans h)
      let rawR (idx : Nat) := if h : idx < t.tree.size then r ⟨idx, h⟩ else false
      let rawU (p : Nat) := if h : p < t.tree.inputs then undef ⟨p, h⟩ else fun _ => false
      let a' := F.put a v (a.choice v) rawR rawU
      have htree : F.isHub v = false := by simp [Framework.isHub, he, Node.isHub]
      have hf := F.tree_not_fixed hK htree
      have haf := F.put_fixed ha hf (a.choice v) rawR rawU
      refine ⟨a', haf, ?_, ?_, ?_⟩
      · intro u hu
        by_cases hu' : u = v
        · subst u
          simp [Framework.allows, he]
        · exact F.put_proper hav _ _ _ u ⟨hu, hu'⟩
      · funext p
        rw [← hinput p]
        apply F.resolveFeed_congr
        · intro s' hs'
          have hm := F.tree_incoming he hs'
          by_cases hf' : F.fixed K s'.val
          · exact F.fixed_choice_unique hF hw hf' (haf _ hf') (hchoice s' hm)
          · obtain ⟨e, he', hs⟩ := F.incoming_wire hm
            let br : F.Branch K v := ⟨e, he', hs.symm ▸ hf'⟩
            have heq : s br = s' := Subtype.ext ((hsrc br).trans hs)
            have h : a.choice (s br).val = choice (s br) := hp br
            have h' : a.choice s'.val = choice s' := by rwa [heq] at h
            have hn : v ≠ s'.val := fun h => by
              have hl := s'.property
              rw [← h] at hl
              omega
            exact (F.put_other (c := a.choice v) (r := rawR) (d := rawU) hn).1.symm.trans h'
        · change a'.undefinedValue v p.val = undef p
          rw [F.put_at.2.2]
          simp [rawU, p.isLt]
      · intro x
        change a'.orientation v x.val = r x
        rw [F.put_at.2.1]
        simp [rawR, x.isLt]
termination_by v.val
decreasing_by all_goals exact hlt

/-- Appendix A.8. The computed world choice is feasible in its upstream
region whenever that region occurs in the reduced graph. -/
theorem lemma_A8_feasibility {n : Nat} {F : Framework n} (hF : WellFormed F)
    {K : F.HubSet} (hK : IsConditioningSet F K) {w : F.World}
    (hw : F.admissibleWorld K w) {v : F.Vertex} (hv : K v) (hd : ¬ F.D0 v) :
    ∃ a : F.Assignment, F.FixedOK K w a ∧ F.ConsistentOn (F.Up K v) a ∧ F.allows a v (w v) := by
  obtain ⟨a, hf, ha, hv', _⟩ := (lemma_A6_local_achievability hF hK hw v hd).1
    (w v) (hw v (hK.hubOnly v hv) hv)
  exact ⟨a, hf, ha, hv'⟩

end Decaf

namespace Decaf

open Label

namespace Framework

variable {n : Nat} (F : Framework n)

/-- Complete a partial assignment from left to right. At each unlocked
hub, a legal choice exists for the already determined option labels. -/
noncomputable def completeChoice (seed : F.Assignment) (locked : F.HubSet)
    (v : F.Vertex) : Choice (F.arity v) :=
  @ite _ (locked v) (Classical.propDecidable _) (seed.choice v)
    (Classical.choose (F.allows_nonempty
      { seed with choice := fun s =>
          if _h : s.val < v.val then completeChoice seed locked s else none } v))
termination_by v.val
decreasing_by exact _h

noncomputable def completion (seed : F.Assignment) (locked : F.HubSet) : F.Assignment :=
  { seed with choice := F.completeChoice seed locked }

theorem completion_locked {seed : F.Assignment} {locked : F.HubSet} {v : F.Vertex}
    (h : locked v) : F.AgreesAt seed (F.completion seed locked) v := by
  refine ⟨?_, rfl, rfl⟩
  change seed.choice v = F.completeChoice seed locked v
  rw [completeChoice, ite_eq_left h]

theorem completion_open {seed : F.Assignment} {locked : F.HubSet} {v : F.Vertex}
    (h : ¬ locked v) : F.allows (F.completion seed locked) v (F.completeChoice seed locked v) := by
  classical
  let prev : F.Assignment :=
    { seed with choice := fun s => if s.val < v.val then F.completeChoice seed locked s else none }
  have he : F.completeChoice seed locked v =
      Classical.choose (F.allows_nonempty prev v) := by rw [completeChoice]; simp [h, prev]
  rw [he]
  apply (F.allows_prefix (a := prev) (b := F.completion seed locked) (fun s hs =>
    ⟨by simp [prev, hs, completion], rfl, rfl⟩)).mp
  exact Classical.choose_spec (F.allows_nonempty prev v)

theorem resolution_exists : Nonempty F.JointChoiceResolution := by
  let base : F.Assignment := ⟨fun _ => none, fun _ _ => false, fun _ _ _ => false⟩
  exact ⟨⟨F.completion base F.emptySet, fun _ => F.completion_open (fun h => h)⟩⟩

def Reaches (u v : F.Vertex) : Prop :=
  ∃ p, Path F F.emptySet F.emptySet u v p

theorem reaches_refl (u : F.Vertex) : F.Reaches u u := ⟨[], .empty (fun h => h)⟩

theorem reaches_trans {u v w : F.Vertex} (h : F.Reaches u v) (h' : F.Reaches v w) :
    F.Reaches u w := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p ++ q, hp.join hq⟩

theorem reaches_edge (e : F.Wire) : F.Reaches e.source e.head :=
  ⟨[e], Path.step e (fun h => h) (fun h => h) (fun h => h)⟩

theorem reaches_le {u v : F.Vertex} (h : F.Reaches u v) : u.val ≤ v.val := by
  obtain ⟨_, hp⟩ := h
  exact hp.source_le

theorem Up_reaches {K : F.HubSet} {u v : F.Vertex} (h : F.Up K v u) : F.Reaches u v := by
  obtain ⟨hn, p, hp⟩ := h
  refine ⟨p, ?_⟩
  clear hn
  induction hp with
  | empty => exact .empty (fun h => h)
  | cons e he _ _ _ ih => exact .cons e he (fun h => h) (fun h => h) ih

theorem deterministic_prefix (hF : WellFormed F) {a : F.Assignment} {v : F.Vertex}
    (hv : F.D0 v) (hprior : ∀ s, s.val < v.val → F.allows a s (a.choice s))
    (ha : F.allows a v (a.choice v)) :
    a.choice v ∈ F.runChoices F.emptySet F.emptyWorld v := by
  have hb := (F.assignment_sound_prefix hF F.emptySet F.emptyWorld a
    (fun _ hf => False.elim hf) v (fun s hs _ => hprior s hs)).1 _ ha
  exact hb.resolve_right (by simp [hv.1])

theorem fixed_in_baseline (hF : WellFormed F) {K : F.HubSet} {w : F.World}
    (hw : F.admissibleWorld K w) {a : F.Assignment} (ha : F.FixedOK K w a)
    {v : F.Vertex} (hv : F.D0 v) : a.choice v ∈ F.runChoices F.emptySet F.emptyWorld v := by
  classical
  have h := ha v (Or.inr hv)
  have hi := (F.run_refines_at hF K w hw v).1
  by_cases hk : K v
  · have he : a.choice v = w v := by simpa [readChoices, hk] using h
    exact hi _ (he.symm ▸ hw v hv.1 hk)
  · exact hi _ (by simpa [readChoices, hk] using h)

theorem deterministic_agrees (hF : WellFormed F) {K : F.HubSet} {w : F.World}
    (hw : F.admissibleWorld K w) {a b : F.Assignment} (ha : F.FixedOK K w a)
    {v : F.Vertex} (hv : F.D0 v) (hprior : ∀ s, s.val ≤ v.val → F.allows b s (b.choice s)) :
    a.choice v = b.choice v := by
  have hp := F.fixed_in_baseline hF hw ha hv
  have hq := F.deterministic_prefix hF hv (fun s hs => hprior s (Nat.le_of_lt hs))
    (hprior v (Nat.le_refl _))
  obtain ⟨_, c, hc⟩ := hv
  rw [hc] at hp hq
  exact (List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm

end Framework

/-- Appendix A.9. Lock the witness for the target and the feasibility
witnesses for cuts that reach it. Condition (b) separates those regions.
Free completion can choose any cuts outside the target's ancestors. -/
theorem lemma_A9_extension {n : Nat} {F : Framework n} (hF : WellFormed F)
    {K : F.HubSet} (hK : IsConditioningSet F K) {w : F.World}
    (hw : F.admissibleWorld K w) {v : F.Vertex} (ht : F.isHub v = false)
    {a : F.Assignment} (ha : F.FixedOK K w a) (hc : F.ConsistentOn (F.Up K v) a) :
    ∃ σ : F.JointChoiceResolution, F.admissibleWorld K σ.choice ∧
      (∀ q, K q → F.Reaches q v → σ.choice q = w q) ∧
      (∀ u, F.Up K v u → F.AgreesAt a σ.toAssignment u) ∧
      ∀ idx, F.resolvedAt σ.toAssignment v idx = F.resolvedAt a v idx := by
  classical
  let Relevant := {h : F.Vertex // K h ∧ F.Reaches h v ∧ ¬ F.D0 h}
  let region : Option Relevant → F.HubSet
    | none => F.Up K v
    | some h => F.Up K h.val
  have hex (h : Relevant) := lemma_A8_feasibility hF hK hw h.property.1 h.property.2.2
  let seeds : Option Relevant → F.Assignment
    | none => a
    | some h => Classical.choose (hex h)
  have hsep := lemma_A7_separation hF hK
  have hnv := F.tree_not_fixed hK ht
  have hdisj (h : Relevant) (u : F.Vertex) (h1 : F.Up K v u) (h2 : F.Up K h.val u) : False := by
    have hh := (hsep.2 hnv h.property.1 h2 h1).1
    have he := Fin.ext (Nat.le_antisymm (F.reaches_le (F.Up_reaches hh))
      (F.reaches_le h.property.2.1))
    exact hnv (Or.inl (he.symm ▸ h.property.1))
  have hd (i j : Option Relevant) (u : F.Vertex) (hi : region i u)
      (hj : region j u) : i = j := by
    cases i <;> cases j
    · rfl
    · exact False.elim (hdisj _ u hi hj)
    · exact False.elim (hdisj _ u hj hi)
    · rename_i i j
      exact congrArg some (Subtype.ext (hsep.1 i.property.1 j.property.1 hi hj))
  obtain ⟨seed, hseed, hs, hcons⟩ := F.combine_consistent hF hK hw region seeds hd
    (fun i => by cases i <;> exact F.Up_closed)
    (fun i => by
      cases i with
      | none => exact ⟨ha, hc⟩
      | some h => exact ⟨(Classical.choose_spec (hex h)).1, (Classical.choose_spec (hex h)).2.1⟩)
  let Z (u : F.Vertex) : Prop := ∃ i, region i u
  let locked (u : F.Vertex) : Prop := Z u ∨ (K u ∧ F.Reaches u v ∧ ¬ F.D0 u)
  let b := F.completion seed locked
  have hclosed : F.AncestorClosed K Z := by
    rintro e ⟨i, hi⟩ hf
    have h : F.AncestorClosed K (region i) := by cases i <;> exact F.Up_closed
    exact ⟨i, h e hi hf⟩
  have hreach (u) (hu : Z u) : F.Reaches u v := by
    obtain ⟨i, hi⟩ := hu
    cases i with
    | none => exact F.Up_reaches hi
    | some h => exact F.reaches_trans (F.Up_reaches hi) h.property.2.1
  have hread (u : F.Vertex) (hu : Z u) (idx : Nat)
      (hprior : ∀ s, s.val < u.val → F.allows b s (b.choice s)) :
      F.resolvedAt seed u idx = F.resolvedAt b u idx := by
    apply F.resolvedAt_congr (a := seed) (b := b) rfl rfl
    intro p hp
    obtain ⟨e, he, he'⟩ := F.incoming_wire hp
    by_cases hd : F.D0 p.val
    · exact F.deterministic_agrees hF hw hseed hd (fun s hlt =>
        hprior s (Nat.lt_of_le_of_lt hlt p.property))
    · by_cases hk : K p.val
      · have hReaches : F.Reaches p.val v := F.reaches_trans
          (he' ▸ he ▸ F.reaches_edge e) (hreach u hu)
        exact (F.completion_locked (locked := locked) (Or.inr ⟨hk, hReaches, hd⟩)).1
      · have hZ : Z p.val := by
          rw [← he']
          exact hclosed e (he.symm ▸ hu) (he'.symm ▸ (fun h => h.elim hk hd))
        exact (F.completion_locked (locked := locked) (Or.inl hZ)).1
  have hperm (u) (hu : locked u) :
      F.allows seed u (seed.choice u) ∧
        ∀ e : F.Wire, e.head = u → ¬ F.fixed K e.source → Z e.source := by
    rcases hu with ⟨i, hi⟩ | hh
    · refine ⟨hcons i u hi, fun e he hf => hclosed e (he.symm ▸ ⟨i, hi⟩) hf⟩
    · let i : Relevant := ⟨u, hh⟩
      have hseedchoice : seed.choice u = w u := by
        have h := hseed u (Or.inl hh.1)
        simpa [Framework.readChoices, hh.1] using h
      have hpre (e : F.Wire) (he : e.head = u) (hf : ¬ F.fixed K e.source) :
          F.Up K u e.source := by
        refine ⟨hf, [e], ?_⟩
        exact he ▸ Path.step e (fun h => hf (Or.inr h)) (fun h => hf (Or.inl h))
          (he.symm ▸ hh.2.2)
      refine ⟨?_, fun e he hf => ⟨some i, hpre e he hf⟩⟩
      rw [hseedchoice]
      have h' := Classical.choose_spec (hex i)
      exact (F.allows_agrees hF hK.hubOnly hw (F.Up_closed (v := u)) h'.1 hseed
        (hs (some i)) hpre).mp h'.2.2
  have valid (u : F.Vertex) : F.allows b u (b.choice u) := by
    apply (WellFounded.induction (InvImage.wf Fin.val Nat.lt_wfRel.wf) u)
    intro x ih
    by_cases hlock : locked x
    · have ⟨hx, hp⟩ := hperm x hlock
      have he := (F.completion_locked (seed := seed) hlock).1
      change seed.choice x = b.choice x at he
      rw [← he]
      cases hnode : F.node x with
      | tree => simp [Framework.allows, hnode]
      | hub hub =>
        apply (F.allows_congr (a := seed) (b := b) ?_).mp hx
        intro s hs'
        obtain ⟨e, he', hs⟩ := F.incoming_wire hs'
        have hHub : F.isHub x = true := by simp [Framework.isHub, hnode, Node.isHub]
        have ht' := F.incoming_tree hF hHub hs'
        have hn : ¬ F.fixed K s.val := F.tree_not_fixed hK ht'
        exact hread s.val (hs ▸ hp e he' (hs.symm ▸ hn)) 0
          (fun p hl => ih p (Nat.lt_trans hl s.property))
    · exact F.completion_open hlock
  let σ : F.JointChoiceResolution := ⟨b, valid⟩
  refine ⟨σ, ((lemma_A4_soundness hF K).1 σ).1, ?_, ?_, ?_⟩
  · intro q hq hr
    have hEq : seed.choice q = w q := by
      simpa [Framework.readChoices, hq] using hseed q (Or.inl hq)
    by_cases hd : F.D0 q
    · exact (F.deterministic_agrees hF hw hseed hd (fun s _ => valid s)).symm.trans hEq
    · exact (F.completion_locked (locked := locked) (Or.inr ⟨hq, hr, hd⟩)).1.symm.trans hEq
  · intro u hu
    obtain ⟨h1, h2, h3⟩ := hs none u hu
    obtain ⟨e1, e2, e3⟩ := F.completion_locked (seed := seed) (locked := locked) (Or.inl (show Z u from ⟨none, hu⟩))
    exact ⟨h1.trans e1, h2.trans e2, h3.trans e3⟩
  · intro idx
    have hv := F.Up_refl hnv
    exact (hread v ⟨none, hv⟩ idx (fun s _ => valid s)).symm.trans
      (F.read_agrees hF hw F.Up_closed ha hseed (hs none) hv idx).symm

/-- Corollary A.1 (World Feasibility). Under a conditioning set K, every
admissible world w is realised on all of K by some genuine joint choice
resolution σ (combining Lemmas A.7 and A.8 directly, without shifting w). -/
theorem admissibleWorld_realizable {n : Nat} {F : Framework n} (hF : WellFormed F)
    {K : F.HubSet} (hK : IsConditioningSet F K) {w : F.World}
    (hw : F.admissibleWorld K w) :
    ∃ σ : F.JointChoiceResolution, ∀ q, K q → σ.choice q = w q := by
  classical
  let Cut := {h : F.Vertex // K h ∧ ¬ F.D0 h}
  let region : Cut → F.HubSet := fun h => F.Up K h.val
  have hex (h : Cut) := lemma_A8_feasibility hF hK hw h.property.1 h.property.2
  let seeds : Cut → F.Assignment := fun h => Classical.choose (hex h)
  have hsep := lemma_A7_separation hF hK
  have hd (i j : Cut) (u : F.Vertex) (hi : region i u) (hj : region j u) : i = j :=
    Subtype.ext (hsep.1 i.property.1 j.property.1 hi hj)
  obtain ⟨seed, hseed, hs, hcons⟩ := F.combine_consistent hF hK hw region seeds hd
    (fun _ => F.Up_closed)
    (fun h => ⟨(Classical.choose_spec (hex h)).1, (Classical.choose_spec (hex h)).2.1⟩)
  let Z (u : F.Vertex) : Prop := ∃ i, region i u
  let locked (u : F.Vertex) : Prop := Z u ∨ (K u ∧ ¬ F.D0 u)
  let b := F.completion seed locked
  have hclosed : F.AncestorClosed K Z := by
    rintro e ⟨i, hi⟩ hf
    exact ⟨i, F.Up_closed e hi hf⟩
  have hread (u : F.Vertex) (hu : Z u) (idx : Nat)
      (hprior : ∀ s, s.val < u.val → F.allows b s (b.choice s)) :
      F.resolvedAt seed u idx = F.resolvedAt b u idx := by
    apply F.resolvedAt_congr (a := seed) (b := b) rfl rfl
    intro p hp
    obtain ⟨e, he, he'⟩ := F.incoming_wire hp
    by_cases hdp : F.D0 p.val
    · exact F.deterministic_agrees hF hw hseed hdp (fun s hlt =>
        hprior s (Nat.lt_of_le_of_lt hlt p.property))
    · by_cases hkp : K p.val
      · exact (F.completion_locked (locked := locked) (Or.inr ⟨hkp, hdp⟩)).1
      · have hZ : Z p.val := by
          rw [← he']
          exact hclosed e (he.symm ▸ hu) (he'.symm ▸ (fun h => h.elim hkp hdp))
        exact (F.completion_locked (locked := locked) (Or.inl hZ)).1
  have hperm (u) (hu : locked u) :
      F.allows seed u (seed.choice u) ∧
        ∀ e : F.Wire, e.head = u → ¬ F.fixed K e.source → Z e.source := by
    rcases hu with ⟨i, hi⟩ | hh
    · refine ⟨hcons i u hi, fun e he hf => hclosed e (he.symm ▸ ⟨i, hi⟩) hf⟩
    · let i : Cut := ⟨u, hh⟩
      have hseedchoice : seed.choice u = w u := by
        have h := hseed u (Or.inl hh.1)
        simpa [Framework.readChoices, hh.1] using h
      have hpre (e : F.Wire) (he : e.head = u) (hf : ¬ F.fixed K e.source) :
          F.Up K u e.source := by
        refine ⟨hf, [e], ?_⟩
        exact he ▸ Path.step e (fun h => hf (Or.inr h)) (fun h => hf (Or.inl h))
          (he.symm ▸ hh.2)
      refine ⟨?_, fun e he hf => ⟨i, hpre e he hf⟩⟩
      rw [hseedchoice]
      have h' := Classical.choose_spec (hex i)
      exact (F.allows_agrees hF hK.hubOnly hw (F.Up_closed (v := u)) h'.1 hseed
        (hs i) hpre).mp h'.2.2
  have valid (u : F.Vertex) : F.allows b u (b.choice u) := by
    apply (WellFounded.induction (InvImage.wf Fin.val Nat.lt_wfRel.wf) u)
    intro x ih
    by_cases hlock : locked x
    · have ⟨hx, hp⟩ := hperm x hlock
      have he := (F.completion_locked (seed := seed) hlock).1
      change seed.choice x = b.choice x at he
      rw [← he]
      cases hnode : F.node x with
      | tree => simp [Framework.allows, hnode]
      | hub hub =>
        apply (F.allows_congr (a := seed) (b := b) ?_).mp hx
        intro s hs'
        obtain ⟨e, he', hs⟩ := F.incoming_wire hs'
        have hHub : F.isHub x = true := by simp [Framework.isHub, hnode, Node.isHub]
        have ht' := F.incoming_tree hF hHub hs'
        have hn : ¬ F.fixed K s.val := F.tree_not_fixed hK ht'
        exact hread s.val (hs ▸ hp e he' (hs.symm ▸ hn)) 0
          (fun p hl => ih p (Nat.lt_trans hl s.property))
    · exact F.completion_open hlock
  let σ : F.JointChoiceResolution := ⟨b, valid⟩
  refine ⟨σ, ?_⟩
  intro q hq
  have hEq : seed.choice q = w q := by
    simpa [Framework.readChoices, hq] using hseed q (Or.inl hq)
  by_cases hdp : F.D0 q
  · exact (F.deterministic_agrees hF hw hseed hdp (fun s _ => valid s)).symm.trans hEq
  · exact (F.completion_locked (locked := locked) (Or.inr ⟨hq, hdp⟩)).1.symm.trans hEq

end Decaf

namespace Decaf

open Label

theorem theorem2_exact {n : Nat} {F : Framework n} (hF : WellFormed F)
    {K : F.HubSet} (hK : IsConditioningSet F K) (u : F.Argument) (b : Bool) :
    inGamma b (F.conditionedLabel K u) ↔ ∃ σ : F.JointChoiceResolution, F.resLabel σ u = b := by
  let p b := ∃ w : F.World, F.admissibleWorld K w ∧ inGamma b (F.runLabel K w u)
  obtain ⟨σ⟩ := F.resolution_exists
  have ⟨hw, hu⟩ := (lemma_A4_soundness hF K).1 σ
  have hp : ∃ b, p b := ⟨F.resLabel σ u, σ.choice, hw, hu u⟩
  constructor
  · intro hb
    obtain ⟨w, hw, hb'⟩ := (inGamma_consensus (p := p) hp b).mp hb
    have ht : F.isHub u.vertex = false := by simp [Framework.isHub, u.inTree, Node.isHub]
    have hd : ¬ F.D0 u.vertex := by simp [Framework.D0, ht]
    obtain ⟨a, ha, hc, he⟩ := F.realize_tree_value u.inTree
      (lemma_A6_local_achievability hF hK hw u.vertex hd).2 u.index b hb'
    obtain ⟨σ', _, _, _, hval⟩ := lemma_A9_extension hF hK hw ht ha hc
    exact ⟨σ', (hval u.index.val).trans he⟩
  · rintro ⟨σ', rfl⟩
    exact theorem2_sound hF K σ' u

/-- Precision monotonicity (anytime refinement): enlarging a conditioning set
K₁ ⊆ K₂ can only refine the conditioned labelling (every decided label of K₁
persists under K₂). -/
theorem conditioning_monotone {n : Nat} {F : Framework n} (hF : WellFormed F)
    {K₁ K₂ : F.HubSet} (hsub : ∀ v, K₁ v → K₂ v) (u : F.Argument) :
    refines (F.conditionedLabel K₂ u) (F.conditionedLabel K₁ u) := by
  intro b hb
  obtain ⟨σ⟩ := F.resolution_exists
  have h1 := (lemma_A4_soundness hF K₁).1 σ
  have h2 := (lemma_A4_soundness hF K₂).1 σ
  let p₁ c := ∃ w : F.World, F.admissibleWorld K₁ w ∧ inGamma c (F.runLabel K₁ w u)
  let p₂ c := ∃ w : F.World, F.admissibleWorld K₂ w ∧ inGamma c (F.runLabel K₂ w u)
  have hp₁ : ∃ c, p₁ c := ⟨F.resLabel σ u, σ.choice, h1.1, h1.2 u⟩
  have hp₂ : ∃ c, p₂ c := ⟨F.resLabel σ u, σ.choice, h2.1, h2.2 u⟩
  obtain ⟨w, hw₂, hbu⟩ := (inGamma_consensus (p := p₂) hp₂ b).mp hb
  have hw₁ : F.admissibleWorld K₁ w := fun v hv hk₁ =>
    (F.run_refines_subset hF hsub w hw₂ v).1 _ (hw₂ v hv (hsub v hk₁))
  have href := (F.run_refines_subset hF hsub w hw₂ u.vertex).2 u.index.val b hbu
  exact (inGamma_consensus (p := p₁) hp₁ b).mpr ⟨w, hw₁, href⟩

namespace Framework

variable {n : Nat} (F : Framework n)

theorem runAt_empty (w : F.World) (v : F.Vertex) :
    F.runAt F.emptySet w v = F.runAt F.emptySet F.emptyWorld v := by
  rw [runAt.eq_1 F F.emptySet w v, runAt.eq_1 F F.emptySet F.emptyWorld v]
  have h (s : Prior v) := runAt_empty w s.val
  simp [emptySet, h]
termination_by v.val
decreasing_by exact s.property

theorem conditioned_empty (u : F.Argument) : F.conditionedLabel F.emptySet u = F.perHubLabel u := by
  let p b := ∃ w : F.World, F.admissibleWorld F.emptySet w ∧ inGamma b (F.runLabel F.emptySet w u)
  have hp : ∃ b, p b := ⟨(F.perHubLabel u).lower, F.emptyWorld, (fun _ _ h => False.elim h),
    (F.perHubLabel u).lower_mem⟩
  apply eq_of_inGamma_iff
  intro b
  refine (inGamma_consensus (p := p) hp b).trans ?_
  constructor
  · rintro ⟨w, _, hb⟩
    simpa only [runLabel, F.runAt_empty w, perHubLabel] using hb
  · intro hb
    exact ⟨F.emptyWorld, fun _ _ hf => False.elim hf, hb⟩

end Framework

theorem read_once_exact {n : Nat} {F : Framework n} (hF : WellFormed F)
    (hro : IsReadOnce F) (u : F.Argument) (b : Bool) :
    inGamma b (F.perHubLabel u) ↔ ∃ σ : F.JointChoiceResolution, F.resLabel σ u = b := by
  rw [← F.conditioned_empty u]
  exact theorem2_exact hF hro u b

theorem fork_set_exact {n : Nat} {F : Framework n} (hF : WellFormed F)
    (u : F.Argument) (b : Bool) :
    inGamma b (F.conditionedLabel (forkSet F) u) ↔
      ∃ σ : F.JointChoiceResolution, F.resLabel σ u = b :=
  theorem2_exact hF (forkSet_is_conditioning_set F) u b

theorem minConditioningSet_exact {n : Nat} {F : Framework n} (hF : WellFormed F)
    (u : F.Argument) (b : Bool) :
    inGamma b (F.conditionedLabel (minConditioningSet F) u) ↔
      ∃ σ : F.JointChoiceResolution, F.resLabel σ u = b :=
  theorem2_exact hF (minConditioningSet_is_conditioning_set hF) u b

end Decaf

namespace Decaf

open Label

/-- Appendix A.4(3) on a partial assignment. A fixed boundary supplies
only its choice, so it can be used without solving its predecessors. -/
theorem lemma_A4_partial_soundness {n : Nat} {F : Framework n} (hF : WellFormed F)
    {K Z : F.HubSet} (hK : ∀ v, K v → F.isHub v = true) {w : F.World}
    {a : F.Assignment} (hf : F.FixedOK K w a) (hc : F.ConsistentOn Z a)
    (hz : F.AncestorClosed K Z) (v : F.Vertex) (hv : Z v) :
    (∀ c, F.allows a v c → c ∈ F.runChoices K w v ∨ F.isHub v = false) ∧
      (∀ idx, inGamma (F.resolvedAt a v idx) ((F.runAt K w v).label idx)) := by
  classical
  cases he : F.node v with
  | hub hub =>
    refine ⟨?_, fun idx => by rw [Framework.runAt, he]; trivial⟩
    have hHub : F.isHub v = true := by simp [Framework.isHub, Node.isHub, he]
    have hold (p : Prior v) (hp : p ∈ F.incoming v) : Z p.val := by
      have ht := F.incoming_tree hF hHub hp
      have hn : ¬ F.fixed K p.val := fun h => Bool.noConfusion (ht.symm.trans (F.fixed_hub hK h))
      obtain ⟨e, he, he'⟩ := F.incoming_wire hp
      exact he' ▸ hz e (he.symm ▸ hv) (he'.symm ▸ hn)
    intro c ha
    left
    rw [F.runChoices_hub he, Hub.mem_choices]
    simp only [Framework.allows, he] at ha
    apply Hub.all_subset_W _ _ ha
    · intro x
      have hprev := (hub.options x).property
      exact (lemma_A4_partial_soundness hF hK hf hc hz (hub.options x).val
        (hold _ (F.option_incoming he x))).2 0
    · cases hp : hub.exhaustive with
      | none => rfl
      | some p =>
        have hprev := p.property
        exact (lemma_A4_partial_soundness hF hK hf hc hz p.val
          (hold _ (F.exhaustive_incoming he hp))).2 0
  | tree t =>
    refine ⟨fun _ _ => Or.inr (by simp [Framework.isHub, he, Node.isHub]), ?_⟩
    intro i
    by_cases hi : i < t.tree.size
    · let x : t.tree.Vertex := ⟨i, hi⟩
      change inGamma (F.resolvedAt a v x.val) ((F.runAt K w v).label x.val)
      rw [F.resolvedAt_tree a he x, F.runAt_tree he x]
      apply (lemma_A2_trees _ _ _ _).mpr
      refine ⟨F.resolvedInputs a t, (fun y => a.orientation v y.val), ?_, rfl⟩
      intro p
      apply F.feed_sound
      intro s hs
      by_cases hfix : F.fixed K s.val
      · exact hf _ hfix
      · obtain ⟨e, he', hs'⟩ := F.incoming_wire (F.tree_incoming he hs)
        have hsZ : Z s.val := hs' ▸ hz e (he'.symm ▸ hv) (hs'.symm ▸ hfix)
        have hprev := s.property
        have hRun := (lemma_A4_partial_soundness hF hK hf hc hz s.val hsZ).1 _
          (hc s.val hsZ)
        have hhub := F.tree_source_hub hF he p s hs
        have hchoice := hRun.resolve_right (by simp [hhub])
        have hk : ¬ K s.val := fun hk => hfix (Or.inl hk)
        simpa only [Framework.readChoices, ite_eq_right hk] using hchoice
    · rw [Framework.runAt, he]
      simp [Framework.runNode, hi, inGamma]
termination_by v.val
decreasing_by all_goals exact hprev

theorem lemma_A4_partial_deterministic {n : Nat} {F : Framework n} (hF : WellFormed F)
    {K Z : F.HubSet} (hK : ∀ v, K v → F.isHub v = true) {w : F.World}
    (hw : F.admissibleWorld K w) {a : F.Assignment} (hf : F.FixedOK K w a)
    (hc : F.ConsistentOn Z a) (hz : F.AncestorClosed K Z) {v : F.Vertex}
    (hv : Z v) (hd : F.D0 v) : F.allows a v (a.choice v) := by
  obtain ⟨c, hc'⟩ := F.allows_nonempty a v
  have ht := ((lemma_A4_partial_soundness hF hK hf hc hz v hv).1 _ hc').resolve_right (by simp [hd.1])
  have hPer := (F.run_refines_at hF K w hw v).1 c ht
  have ha := F.fixed_in_baseline hF hw hf hd
  obtain ⟨_, d, he⟩ := hd
  rw [he] at hPer ha
  exact ((List.mem_singleton.mp hPer).trans (List.mem_singleton.mp ha).symm) ▸ hc'

namespace Framework

variable {n : Nat} (F : Framework n)

def InCone (K : F.HubSet) (v : F.Vertex) : Prop := ∃ h, K h ∧ F.Reaches h v

theorem run_outside_cone_at (hF : WellFormed F) (K : F.HubSet) (w : F.World) (v : F.Vertex)
    (hv : ¬ F.InCone K v) :
    F.runChoices K w v = F.runChoices F.emptySet F.emptyWorld v ∧
    ∀ idx, (F.runAt K w v).label idx = (F.runAt F.emptySet F.emptyWorld v).label idx := by
  classical
  have hprev (s : Prior v) (hs : s ∈ F.incoming v) : ¬ F.InCone K s.val := by
    rintro ⟨h, hk, hr⟩
    obtain ⟨e, he, he'⟩ := F.incoming_wire hs
    have hl := F.reaches_edge e
    rw [he, he'] at hl
    exact hv ⟨h, hk, F.reaches_trans hr hl⟩
  cases he : F.node v with
  | hub h =>
    refine ⟨?_, fun idx => by rw [runAt, he, runAt, he]; rfl⟩
    rw [F.runChoices_hub he, F.runChoices_hub he]
    have hopt (x : Fin (F.arity v)) :
        (F.runAt K w (h.options x).val).label 0 =
          (F.runAt F.emptySet F.emptyWorld (h.options x).val).label 0 :=
      (run_outside_cone_at hF K w (h.options x).val
        (hprev _ (F.option_incoming he x))).2 0
    simp only [hopt]
    cases hE : h.exhaustive with
    | none => rfl
    | some e =>
      have hlt := e.property
      have h := (run_outside_cone_at hF K w e.val
        (hprev _ (F.exhaustive_incoming he hE))).2 0
      simp only [Option.elim_some, h]
  | tree t =>
    refine ⟨?_, ?_⟩
    · rw [runChoices, runChoices, runAt, he, runAt, he]
      rfl
    · intro idx
      by_cases hi : idx < t.tree.size
      · let x : t.tree.Vertex := ⟨idx, hi⟩
        change (F.runAt K w v).label x.val = (F.runAt F.emptySet F.emptyWorld v).label x.val
        rw [F.runAt_tree he, F.runAt_tree he]
        congr 1
        funext p
        have hs (s : Prior v) (hs : s ∈ (t.feed p).sources) :
            F.readChoices K w s.val = F.readChoices F.emptySet F.emptyWorld s.val ∧
              (F.readChoices K w s.val) ≠ [] := by
          have hOutside := hprev s (F.tree_incoming he hs)
          have hk : ¬ K s.val := fun hz => hOutside ⟨s.val, hz, F.reaches_refl s.val⟩
          have hlt := s.property
          have h := (run_outside_cone_at hF K w s.val hOutside).1
          obtain ⟨c, hc⟩ := F.read_nonempty (K := K) (w := w) (F.tree_source_hub hF he p s hs)
          exact ⟨by simpa [readChoices, hk, emptySet] using h, fun hz => by simp [hz] at hc⟩
        apply eq_of_inGamma_iff
        intro b
        apply Iff.intro
        · apply F.feed_refines
          intro s h
          obtain ⟨heq, hn⟩ := hs s h
          exact ⟨hn, heq ▸ hn, fun c hc => heq ▸ hc⟩
        · apply F.feed_refines
          intro s h
          obtain ⟨heq, hn⟩ := hs s h
          exact ⟨heq ▸ hn, hn, fun c hc => heq.symm ▸ hc⟩
      · rw [runAt, he, runAt, he]
        simp only [runNode, hi, dite_false]
termination_by v.val
decreasing_by all_goals first | exact (h.options _).property | exact hlt

theorem conditioned_outside_cone (hF : WellFormed F) (K : F.HubSet) (u : F.Argument)
    (hu : ¬ F.InCone K u.vertex) : F.conditionedLabel K u = F.perHubLabel u := by
  obtain ⟨σ⟩ := F.resolution_exists
  have hw := ((lemma_A4_soundness hF K).1 σ).1
  have he (w : F.World) : F.runLabel K w u = F.perHubLabel u :=
    (F.run_outside_cone_at hF K w u.vertex hu).2 u.index.val
  let p b := ∃ w : F.World, F.admissibleWorld K w ∧ inGamma b (F.runLabel K w u)
  obtain ⟨b, hb⟩ := gamma_nonempty (F.perHubLabel u)
  have hp : ∃ b, p b := ⟨b, σ.choice, hw, (he σ.choice).symm ▸ hb⟩
  apply eq_of_inGamma_iff
  intro c
  exact (inGamma_consensus (p := p) hp c).trans
    ⟨fun ⟨w, _, hh⟩ => he w ▸ hh, fun hh => ⟨σ.choice, hw, (he σ.choice).symm ▸ hh⟩⟩

end Framework
end Decaf

