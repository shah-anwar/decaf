import Decaf.Exactness

namespace Decaf.Examples

open Label

private abbrev singletonTree : ReplyTree where
  size := 1
  nonempty := by decide
  parent _ := none
  root_only _ := by simp
  argument _ := .ordinary
  inputs := 0
  inputTarget p := p.elim0
  inputKind p := p.elim0

/-- An ordinary root with one gate attacker per input. -/
private abbrev gateTree (k : Nat) : ReplyTree where
  size := k + 1
  nonempty := Nat.zero_lt_succ _
  parent v := if h : v.val = 0 then none else some ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.pos_of_ne_zero h, false⟩
  root_only v := by by_cases h : v.val = 0 <;> simp [h]
  argument v := if v.val = 0 then .ordinary else .gate
  inputs := k
  inputTarget p := p.succ
  inputKind _ := .virtualAttacker

def H_3 : Fin 9 := 3
def H_4 : Fin 9 := 7
private def q2 : Fin 9 := 4
private def discharge : Fin 9 := 8

private def arity (v : Fin 9) : Nat :=
  if v.val = 3 ∨ v.val = 7 then 2 else 0

private abbrev prior {v : Fin 9} (u : Fin 9) (h : u.val < v.val := by decide) : Prior v :=
  ⟨u, h⟩

private abbrev leaf (v : Fin 9) : TreeNode arity v :=
  ⟨singletonTree, fun p => p.elim0⟩

private abbrev NSAIDGate : TreeNode arity q2 :=
  ⟨gateTree 1, fun _ => .hubGate .all (prior H_3) [] (fun x => .constant (x.val == 1))⟩

private abbrev dischargeTreeWith (serial : Bool) : TreeNode arity discharge :=
  ⟨gateTree 2, fun p =>
    if p.val = 0 ∧ serial = false then .hubGate .all (prior H_3) [] (fun x => .constant (x.val == 0))
    else .hubGate .all (prior H_4) [] (fun x => .constant (x.val == 0))⟩

private abbrev dischargeTree := dischargeTreeWith false

private def analgesia : HubNode arity H_3 where
  options x := if x.val = 0 then prior 0 else prior 1
  exhaustive := some (prior 2)
  dependency := false
  positive _ := false

private def anaesthesia : HubNode arity H_4 where
  options x := if x.val = 0 then prior 5 else prior q2
  exhaustive := some (prior 6)
  dependency := false
  positive _ := false

private def figNode (serial : Bool) (v : Fin 9) : Node arity v :=
  if h : H_3 = v then h ▸ Node.hub analgesia
  else if h : q2 = v then h ▸ Node.tree NSAIDGate
  else if h : H_4 = v then h ▸ Node.hub anaesthesia
  else if h : discharge = v then h ▸ Node.tree (dischargeTreeWith serial)
  else .tree (leaf v)

private abbrev figWith (serial : Bool) : Framework 9 := ⟨arity, figNode serial, fun _ => false⟩

abbrev fig3 : Framework 9 := figWith false

def g_c : fig3.Argument := ⟨q2, NSAIDGate, rfl, ⟨1, by decide⟩, by decide⟩
def g_3 : fig3.Argument := ⟨discharge, dischargeTree, rfl, ⟨1, by decide⟩, by decide⟩
def g_4 : fig3.Argument := ⟨discharge, dischargeTree, rfl, ⟨2, by decide⟩, by decide⟩
def y : fig3.Argument := ⟨discharge, dischargeTree, rfl, ⟨0, by decide⟩, by decide⟩

abbrev onlyH3 : fig3.HubSet := fun v => v = H_3
abbrev onlyH4 : fig3.HubSet := fun v => v = H_4

private theorem fin9_cases (v : Fin 9) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = H_3 ∨ v = q2 ∨ v = 5 ∨
    v = 6 ∨ v = H_4 ∨ v = discharge := by
  have hv := v.isLt
  simp only [Fin.ext_iff, H_3, H_4, q2, discharge]
  change v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨
    v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8
  omega

private theorem local_leaf {serial : Bool} (v : Fin 9)
    (hn : (figWith serial).node v = .tree (leaf v)) : (figWith serial).LocalWellFormed v := by
  unfold Framework.LocalWellFormed
  rw [hn]
  simp
  exact fun p => p.elim0

private theorem gateTree_no_mutual (k : Nat) (v : (gateTree k).Vertex)
    (p : Parent v) (h : (gateTree k).parent v = some p) :
    p.isMutual = false := by
  simp only [gateTree] at h
  split at h
  · contradiction
  · cases h
    rfl

private theorem gateTree_gate_fields (k : Nat) (x : (gateTree k).Vertex)
    (hx : (gateTree k).argument x = .gate) :
    (∃ p, (gateTree k).parent x = some p) ∧
    (∀ y p, (gateTree k).parent y = some p → p.vertex = x → p.isMutual = false) ∧
    ∃ p : (gateTree k).Input, (gateTree k).inputTarget p = x ∧
      (gateTree k).inputKind p = .virtualAttacker ∧
      ∀ q, (gateTree k).inputTarget q = x → (gateTree k).inputKind q = .virtualAttacker → q = p := by
  have hzero : x.val ≠ 0 := by
    intro h
    simp [h] at hx
  refine ⟨⟨⟨⟨0, Nat.zero_lt_succ _⟩, Nat.pos_of_ne_zero hzero, false⟩, by simp [gateTree, hzero]⟩,
    fun z p hz _ => gateTree_no_mutual k z p hz, ?_⟩
  have hlt := x.isLt
  change x.val < k + 1 at hlt
  let p : Fin k := ⟨x.val - 1, by omega⟩
  have hT : p.succ = x := by apply Fin.ext; change x.val - 1 + 1 = x.val; omega
  refine ⟨p, hT, rfl, ?_⟩
  intro q hq _
  apply Fin.succ_inj.mp
  exact hq.trans hT.symm

private theorem gateTree_no_helper (k : Nat) (x : (gateTree k).Vertex) :
    (gateTree k).argument x ≠ .gateRelianceHelper := by
  by_cases h : x.val = 0 <;> simp [h]

private theorem figWith_wellFormed (serial : Bool) : WellFormed (figWith serial) := by
  refine ⟨?_, ?_, ?_, (fun _ _ h => by cases h), ?_⟩
  · intro v
    rcases fin9_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_leaf _ rfl
    · exact local_leaf _ rfl
    · exact local_leaf _ rfl
    · change 0 < 2 ∧ (some (prior (v := H_3) 2) = none ↔ 2 = 1) ∧
        false = false ∧ (∀ _ : Prior H_3, _ → false = false)
      exact ⟨by decide, by simp, rfl, fun _ _ => rfl⟩
    · change (∀ p : Fin 1, _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _ ∧ _ ∧ _
      refine ⟨fun p => ?_, gateTree_gate_fields 1, fun x hx => False.elim
        (gateTree_no_helper 1 x hx), rfl⟩
      exact ⟨by simp, by simp, fun j => j.elim0, rfl, rfl⟩
    · exact local_leaf _ rfl
    · exact local_leaf _ rfl
    · change 0 < 2 ∧ (some (prior (v := H_4) 6) = none ↔ 2 = 1) ∧
        false = false ∧ (∀ _ : Prior H_4, _ → false = false)
      exact ⟨by decide, by simp, rfl, fun _ _ => rfl⟩
    · change (∀ p : Fin 2, _) ∧ _ ∧ _ ∧ _
      refine ⟨?_, gateTree_gate_fields 2, fun x hx => False.elim
        (gateTree_no_helper 2 x hx), rfl⟩
      intro p
      have hp : p = 0 ∨ p = 1 := by
        have hl := p.isLt
        simp only [Fin.ext_iff]
        change p.val = 0 ∨ p.val = 1
        omega
      rcases hp with rfl | rfl <;> cases serial <;>
        exact ⟨by simp, by simp, fun j => j.elim0, rfl, rfl⟩
  · cases serial <;> decide
  · cases serial <;> decide
  · change ∀ t, (figWith serial).isHub t = false → (false = true ↔
        ∃ h : Fin 9, h ∈ (figWith serial).outgoing t ∧ ((figWith serial).node h).isDependencyHub = true)
    cases serial <;> decide

theorem fig3_wellFormed : WellFormed fig3 := figWith_wellFormed false

end Decaf.Examples

namespace Decaf.Examples

open Label

private theorem gateTree_attacks {k : Nat} (a b : (gateTree k).Vertex) :
    (gateTree k).Attacks a b ↔ a.val ≠ 0 ∧ b.val = 0 := by
  constructor
  · rintro (⟨p, hp, hv⟩ | ⟨p, hp, _, hm⟩)
    · simp only [gateTree] at hp
      split at hp
      · contradiction
      · cases hp
        exact ⟨by assumption, congrArg Fin.val hv.symm⟩
    · rw [gateTree_no_mutual k b p hp] at hm
      cases hm
  · rintro ⟨ha, hb⟩
    exact Or.inl ⟨⟨⟨0, Nat.zero_lt_succ _⟩, Nat.pos_of_ne_zero ha, false⟩,
      by simp [gateTree, ha], Fin.ext hb.symm⟩

private theorem gateTree_gate_in (k : Nat) (i : (gateTree k).Input → Label) (p : Fin k) :
    (gateTree k).groundedTree i p.succ = .in_ ↔ i p = .out := by
  rw [(gateTree k).grounded_in_rule]
  constructor
  · intro h
    exact h.2 p rfl
  · intro h
    refine ⟨fun a ha => False.elim (Nat.succ_ne_zero _ ((gateTree_attacks a p.succ).mp ha).2), ?_⟩
    intro q hq
    change q.succ = p.succ at hq
    rwa [Fin.succ_inj.mp hq]

private theorem gateTree_root_out (k : Nat) (i : (gateTree k).Input → Label) :
    (gateTree k).groundedTree i (gateTree k).root = .out ↔ ∃ p, i p = .out := by
  rw [(gateTree k).grounded_out_rule]
  constructor
  · rintro (⟨a, ha, hi⟩ | ⟨p, hp, _⟩)
    · have hn := ((gateTree_attacks a (gateTree k).root).mp ha).1
      have hl := a.isLt
      change a.val < k + 1 at hl
      let p : Fin k := ⟨a.val - 1, by omega⟩
      have h : p.succ = a := by apply Fin.ext; change a.val - 1 + 1 = a.val; omega
      exact ⟨p, (gateTree_gate_in k i p).mp (h.symm ▸ hi)⟩
    · have h := congrArg Fin.val hp
      change p.val + 1 = 0 at h
      omega
  · rintro ⟨p, hp⟩
    exact Or.inl ⟨p.succ, (gateTree_attacks p.succ _).mpr ⟨Nat.succ_ne_zero _, rfl⟩,
      (gateTree_gate_in k i p).mpr hp⟩

private theorem leaf_in {serial : Bool} (K : (figWith serial).HubSet) (w : (figWith serial).World) {v : Fin 9}
    (hv : (figWith serial).node v = .tree (leaf v)) : ((figWith serial).runAt K w v).label 0 = .in_ := by
  change ((figWith serial).runAt K w v).label singletonTree.root.val = .in_
  rw [(figWith serial).runAt_tree hv singletonTree.root]
  apply singletonTree.grounded_in_rule.mpr
  exact ⟨fun a ha => by simp [ReplyTree.Attacks, singletonTree] at ha, fun p => p.elim0⟩

private def first (v : Fin 9) (h : 0 < arity v := by decide) : Choice (arity v) :=
  some ⟨0, h⟩
private def second (v : Fin 9) (h : 1 < arity v := by decide) : Choice (arity v) :=
  some ⟨1, h⟩

private theorem H3_choices {serial : Bool} (K : (figWith serial).HubSet) (w : (figWith serial).World) :
    (figWith serial).runChoices K w H_3 = [first H_3, second H_3] := by
  rw [(figWith serial).runChoices_hub (show (figWith serial).node H_3 = .hub analgesia from rfl)]
  have h0 := leaf_in (serial := serial) K w (v := 0) rfl
  have h1 := leaf_in (serial := serial) K w (v := 1) rfl
  have h2 := leaf_in (serial := serial) K w (v := 2) rfl
  simp only [analgesia, Option.elim_some]
  have hr (x : Fin ((figWith serial).arity H_3)) :
      ((figWith serial).runAt K w (if x.val = 0 then prior (v := H_3) 0 else prior 1).val).label 0 = .in_ := by
    by_cases he : x.val = 0
    · rw [ite_eq_left he]; exact h0
    · rw [ite_eq_right he]; exact h1
  simp only [hr]
  change Hub.choices _ (((figWith serial).runAt K w (2 : Fin 9)).label 0) = _
  rw [h2]
  rfl

private theorem H4_choices {serial : Bool} (K : (figWith serial).HubSet) (w : (figWith serial).World) :
    (figWith serial).runChoices K w H_4 =
      if ((figWith serial).runAt K w q2).label 0 = .out then [first H_4] else [first H_4, second H_4] := by
  rw [(figWith serial).runChoices_hub (show (figWith serial).node H_4 = .hub anaesthesia from rfl)]
  have h5 := leaf_in (serial := serial) K w (v := 5) rfl
  have h6 := leaf_in (serial := serial) K w (v := 6) rfl
  simp only [anaesthesia, Option.elim_some]
  generalize h : ((figWith serial).runAt K w q2).label 0 = s
  have hr (x : Fin ((figWith serial).arity H_4)) :
      ((figWith serial).runAt K w (if x.val = 0 then prior (v := H_4) 5 else prior q2).val).label 0 =
        if x.val = 0 then .in_ else s := by
    by_cases he : x.val = 0
    · rw [ite_eq_left he, ite_eq_left he]; exact h5
    · rw [ite_eq_right he, ite_eq_right he]; exact h
  simp only [hr]
  change Hub.choices _ (((figWith serial).runAt K w (6 : Fin 9)).label 0) = _
  rw [h6]
  cases s <;> rfl

private theorem NSAID_root_out {serial : Bool} (K : (figWith serial).HubSet) (w : (figWith serial).World) :
    ((figWith serial).runAt K w q2).label 0 = .out ↔
      (figWith serial).runFeed (NSAIDGate.feed ⟨0, by decide⟩) (fun s => (figWith serial).readChoices K w s.val) = .out := by
  change ((figWith serial).runAt K w q2).label NSAIDGate.tree.root.val = .out ↔ _
  rw [(figWith serial).runAt_tree (show (figWith serial).node q2 = .tree NSAIDGate from rfl) NSAIDGate.tree.root]
  change (gateTree 1).groundedTree _ (gateTree 1).root = .out ↔ _
  rw [gateTree_root_out]
  constructor
  · rintro ⟨p, h⟩
    rw [Subsingleton.elim p ⟨0, by decide⟩] at h
    exact h
  · exact fun h => ⟨⟨0, by decide⟩, h⟩

private theorem H3_live {serial : Bool} : ¬ (figWith serial).D0 H_3 := by
  rintro ⟨_, c, hc⟩
  rw [H3_choices] at hc
  have h := congrArg List.length hc
  cases h

private theorem H4_live {serial : Bool} : ¬ (figWith serial).D0 H_4 := by
  rintro ⟨_, c, hc⟩
  have hn : ((figWith serial).runAt (figWith serial).emptySet (figWith serial).emptyWorld q2).label 0 ≠ .out := by
    intro hq
    have hq' := (NSAID_root_out (figWith serial).emptySet (figWith serial).emptyWorld).mp hq
    have h : (figWith serial).readChoices (figWith serial).emptySet (figWith serial).emptyWorld H_3 =
        [first H_3, second H_3] := by simp [Framework.readChoices, Framework.emptySet, H3_choices]
    change (HubTemplate.label .all ((figWith serial).readChoices _ _ H_3)
      (fun x : Fin ((figWith serial).arity H_3) => ofBool (x.val == 1))).complement = .out at hq'
    rw [h] at hq'
    cases hq'
  rw [H4_choices, ite_eq_right hn] at hc
  have h := congrArg List.length hc
  cases h

private def toQ2 : fig3.Wire := ⟨q2, ⟨0, by decide⟩⟩
private def toH4 : fig3.Wire := ⟨H_4, ⟨1, by decide⟩⟩
private def directY : fig3.Wire := ⟨discharge, ⟨0, by decide⟩⟩
private def fromH4 : fig3.Wire := ⟨discharge, ⟨1, by decide⟩⟩

private theorem tree_live {v : Fin 9} (h : fig3.isHub v = false) : ¬ fig3.D0 v := by
  simp [Framework.D0, h]

private theorem H4_trace {v : Fin 9} {p : List fig3.Wire}
    (h : Path fig3 fig3.D0 onlyH3 H_4 v p) :
    (v = H_4 ∧ p = []) ∨ (v = discharge ∧ p = [fromH4]) := by
  cases h with
  | empty => exact Or.inl ⟨rfl, rfl⟩
  | cons e hs _ _ htail =>
    have hm : e ∈ fig3.wiresFrom H_4 := (fig3.mem_wiresFrom e H_4).mpr hs
    have he : fig3.wiresFrom H_4 = [fromH4] := by decide
    rw [he] at hm
    have hf := List.mem_singleton.mp hm
    subst e
    cases htail with
    | empty => exact Or.inr ⟨rfl, rfl⟩
    | cons e hs _ _ _ =>
      have hm := (fig3.mem_wiresFrom e discharge).mpr hs
      have he : fig3.wiresFrom discharge = [] := by decide
      simp [he] at hm

theorem fig3_H3_conditioning : IsConditioningSet fig3 onlyH3 := by
  refine ⟨fun v hv => hv.symm ▸ (by decide : fig3.isHub H_3 = true), ?_, ?_⟩
  · intro u v p q hu hk hp hq
    have hubs : ∀ u : Fin 9, fig3.isHub u = true → u = H_3 ∨ u = H_4 := by decide
    rcases hubs u hu with h | rfl
    · exact False.elim (hk h)
    · rcases H4_trace hp with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;>
      rcases H4_trace hq with ⟨hv', rfl⟩ | ⟨hv', rfl⟩
      · rfl
      · have he := hv.symm.trans hv'
        cases (by decide : H_4 ≠ discharge) he
      · have he := hv.symm.trans hv'
        cases (by decide : discharge ≠ H_4) he
      · rfl
  · intro u v w p q hu hk hv hp hq
    have hubs : ∀ u : Fin 9, fig3.isHub u = true → u = H_3 ∨ u = H_4 := by decide
    rcases hubs u hu with h | rfl
    · exact False.elim (hk h)
    · have h := hp.source_le
      change v = H_3 at hv
      subst v
      exact False.elim ((by decide : ¬ H_4.val ≤ H_3.val) h)

theorem fig3_H4_not_conditioning : ¬ IsConditioningSet fig3 onlyH4 := by
  intro h
  have hp : Path fig3 fig3.D0 onlyH4 H_3 H_4 [toQ2, toH4] :=
    .cons toQ2 rfl H3_live (by decide) (.cons toH4 rfl (tree_live (by decide)) (by decide)
      (.empty H4_live))
  have hq : Path fig3 fig3.D0 onlyH4 H_3 discharge [directY] :=
    .cons directY rfl H3_live (by decide) (.empty (tree_live (by decide)))
  have hv := h.confined (by decide : fig3.isHub H_3 = true)
    (by decide : ¬ onlyH4 H_3) (rfl : onlyH4 H_4) hp hq
  have hn : ¬ Path.Visits H_3 [toQ2, toH4] discharge := by
    simp [Path.Visits, toQ2, toH4, q2, H_3, H_4, discharge]
  exact hn hv

private theorem conditioned_run_out (w : fig3.World) (hw : fig3.admissibleWorld onlyH3 w) :
    fig3.runLabel onlyH3 w y = .out := by
  classical
  have hs := hw H_3 (by decide) rfl
  rw [H3_choices] at hs
  simp at hs
  have hr3 : fig3.readChoices onlyH3 w H_3 = [w H_3] := by
    simp [Framework.readChoices, onlyH3]
  change (fig3.runAt onlyH3 w discharge).label dischargeTree.tree.root.val = .out
  rw [fig3.runAt_tree (show fig3.node discharge = .tree dischargeTree from rfl)
    dischargeTree.tree.root]
  apply (gateTree_root_out 2 _).mpr
  rcases hs with hp | hp
  · refine ⟨0, ?_⟩
    change (HubTemplate.label .all (fig3.readChoices _ _ H_3)
      (fun x : Fin (fig3.arity H_3) => ofBool (x.val == 0))).complement = .out
    rw [hr3, hp]
    rfl
  · have hq2 : (fig3.runAt onlyH3 w q2).label 0 = .out := by
      apply (NSAID_root_out _ _).mpr
      change (HubTemplate.label .all (fig3.readChoices _ _ H_3)
        (fun x : Fin (fig3.arity H_3) => ofBool (x.val == 1))).complement = .out
      rw [hr3, hp]
      rfl
    have hr4 : fig3.readChoices onlyH3 w H_4 = [first H_4] := by
      have hh : ¬ onlyH3 H_4 := by decide
      simp [Framework.readChoices, hh, H4_choices, hq2]
    refine ⟨1, ?_⟩
    change (HubTemplate.label .all (fig3.readChoices _ _ H_4)
      (fun x : Fin (fig3.arity H_4) => ofBool (x.val == 0))).complement = .out
    rw [hr4]
    rfl

theorem fig3_conditioned_y_out : conditionedLabel fig3 onlyH3 y = Label.out := by
  obtain ⟨σ⟩ := fig3.resolution_exists
  have hw := ((lemma_A4_soundness fig3_wellFormed onlyH3).1 σ).1
  let p b := ∃ w : fig3.World, fig3.admissibleWorld onlyH3 w ∧ inGamma b (fig3.runLabel onlyH3 w y)
  have he : ∃ b, p b := ⟨false, σ.choice, hw, (conditioned_run_out σ.choice hw).symm ▸ rfl⟩
  apply decided_of_forall_inGamma _ false
  intro b hb
  obtain ⟨w, ha, h⟩ := (inGamma_consensus (p := p) he b).mp hb
  simpa only [conditioned_run_out w ha, inGamma] using h

/-- A Figure 3 variant with both feeds into the discharge tree coming
from `H_4`. The only wire out of `H_3` feeds a reply tree of `H_4`. -/
abbrev serialFork : Framework 9 := figWith true

theorem serialFork_wellFormed : WellFormed serialFork := figWith_wellFormed true

private def serialToQ2 : serialFork.Wire := ⟨q2, ⟨0, by decide⟩⟩
private def serialToH4 : serialFork.Wire := ⟨H_4, ⟨1, by decide⟩⟩
private def parallelFeed (i : Fin 2) : serialFork.Wire := ⟨discharge, i⟩

private theorem parallelFeed_path (i : Fin 2) :
    Path serialFork serialFork.D0 serialFork.emptySet H_4 discharge [parallelFeed i] := by
  have source : ∀ i, (parallelFeed i).source = H_4 := by decide
  have live : ¬ serialFork.D0 discharge := by
    have tree : serialFork.isHub discharge = false := by decide
    simp [Framework.D0, tree]
  exact .cons (parallelFeed i) (source i) (H4_live (serial := true)) (fun h => h) (.empty live)

theorem serialFork_H4_in_min : minConditioningSet serialFork H_4 :=
  .fork (by decide) (H4_live (serial := true)) (by decide)
    (parallelFeed_path 0) (parallelFeed_path 1)

theorem serialFork_H3_in_forkSet : forkSet serialFork H_3 := by
  have live : ¬ serialFork.D0 q2 := by
    have tree : serialFork.isHub q2 = false := by decide
    simp [Framework.D0, tree]
  have upstream : Path serialFork serialFork.D0 serialFork.emptySet H_3 H_4 [serialToQ2, serialToH4] :=
    .cons serialToQ2 rfl (H3_live (serial := true)) (fun h => h)
      (.cons serialToH4 rfl live (fun h => h) (.empty (H4_live (serial := true))))
  exact ⟨by decide, discharge, _, _, upstream.join (parallelFeed_path 0),
    upstream.join (parallelFeed_path 1), by decide⟩

theorem serialFork_H3_not_in_min : ¬ minConditioningSet serialFork H_3 := by
  have sole (e : serialFork.Wire) (source : e.source = H_3) : e = serialToQ2 := by
    have hm := (serialFork.mem_wiresFrom e H_3).mpr source
    have hw : serialFork.wiresFrom H_3 = [serialToQ2] := by decide
    rw [hw] at hm
    exact List.mem_singleton.mp hm
  intro h
  cases h with
  | fork _ _ different left right =>
    cases left with
    | cons e he _ _ _ =>
      cases right with
      | cons f hf _ _ _ => exact different ((sole _ he).trans (sole _ hf).symm)
  | branch _ _ _ different path hf _ =>
    cases path with
    | cons e he _ _ _ => exact different ((sole _ he).trans (sole _ hf).symm)

theorem serialFork_strict_subset :
    (∀ u, minConditioningSet serialFork u → forkSet serialFork u) ∧
      ∃ u, forkSet serialFork u ∧ ¬ minConditioningSet serialFork u :=
  ⟨minConditioningSet_subset_forkSet, H_3, serialFork_H3_in_forkSet, serialFork_H3_not_in_min⟩

/-- Witness that a dependency gate may read a multi-option rival dependency hub
(preserving well-formedness when a 1-Hub acquires a rival). -/
private def rivalArity (v : Fin 7) : Nat :=
  if v.val = 3 then 2 else if v.val = 5 then 1 else 0

private abbrev rivalPrior {v : Fin 7} (u : Fin 7) (h : u.val < v.val := by decide) : Prior v :=
  ⟨u, h⟩

private def rivalHub : HubNode rivalArity 3 where
  options x := if x.val = 0 then rivalPrior 0 else rivalPrior 1
  exhaustive := some (rivalPrior 2)
  dependency := true
  positive x := x.val == 0

private def oneDepHub : HubNode rivalArity 5 where
  options _ := rivalPrior 4
  exhaustive := none
  dependency := true
  positive _ := true

private abbrev rivalDepTarget : TreeNode rivalArity 6 :=
  ⟨gateTree 1, fun _ => .dependencyGate ⟨.all, [(1, rivalPrior 3), (1, rivalPrior 5)]⟩⟩

private def rivalNode (v : Fin 7) : Node rivalArity v :=
  if h : (3 : Fin 7) = v then h ▸ Node.hub rivalHub
  else if h : (5 : Fin 7) = v then h ▸ Node.hub oneDepHub
  else if h : (6 : Fin 7) = v then h ▸ Node.tree rivalDepTarget
  else .tree ⟨singletonTree, fun p => p.elim0⟩

abbrev rivalDepGate : Framework 7 :=
  ⟨rivalArity, rivalNode, fun v => v.val < 6⟩

private theorem fin7_cases (v : Fin 7) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
  have hv := v.isLt
  simp only [Fin.ext_iff]
  change v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6
  omega

private theorem rival_local_leaf (v : Fin 7)
    (hn : rivalDepGate.node v = .tree ⟨singletonTree, fun p => p.elim0⟩) :
    rivalDepGate.LocalWellFormed v := by
  unfold Framework.LocalWellFormed
  rw [hn]
  simp
  exact fun p => p.elim0

theorem rivalDepGate_wellFormed : WellFormed rivalDepGate := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro v
  rcases fin7_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rival_local_leaf _ rfl
  · exact rival_local_leaf _ rfl
  · exact rival_local_leaf _ rfl
  · change 0 < 2 ∧ (some (rivalPrior (v := 3) 2) = none ↔ 2 = 1) ∧
      true = true ∧ (∀ p ∈ (Node.hub rivalHub).incoming, decide (p.val.val < 6) = true)
    refine ⟨by decide, by simp, rfl, fun p _ => by have := p.property; simp only [decide_eq_true_eq]; omega⟩
  · exact rival_local_leaf _ rfl
  · change 0 < 1 ∧ (none = none ↔ 1 = 1) ∧
      true = true ∧ (∀ p ∈ (Node.hub oneDepHub).incoming, decide (p.val.val < 6) = true)
    refine ⟨by decide, by simp, rfl, fun p _ => by have := p.property; simp only [decide_eq_true_eq]; omega⟩
  · change (∀ p : Fin 1, _) ∧ _ ∧ _ ∧ _
    refine ⟨fun _ => ?_, gateTree_gate_fields 1, fun x hx => False.elim
      (gateTree_no_helper 1 x hx), rfl⟩
    refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    intro s hs
    simp at hs
    rcases hs with rfl | rfl <;> rfl

end Decaf.Examples

