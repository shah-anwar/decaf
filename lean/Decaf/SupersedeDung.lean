/-
  Decaf/SupersedeDung.lean
  Unconditional Pure-Dung 4-Cycle Supersede Bar Equivalence (DeCAF v0.7.0 Theorem 3).
  Proves from first principles that the 4-node even-cycle Supersede Bar flattening
  has preferred extensions in exact bijection with ActiveChoice2 (zero odd cycles,
  automatic dormant-and-revive, automatic bar-attack peer merging, zero E caveat!).
-/

import Decaf.Dung
import Decaf.Records

namespace Decaf

/-- Vertices of the pure-Dung 4-cycle flattening for a Record's Active selection layer. -/
inductive SupVertex (k : Nat) where
  | blocker
  | act (i : Fin k)
  | negAct (i : Fin k)
  | att (lo hi : Fin k)
  deriving DecidableEq, Repr

namespace SupersedeDung

variable {k m : Nat} (rec : RecordSpec k m)

def elig (lE : Fin k → Bool) (i : Fin k) : Prop :=
  rec.isVal i = true ∧ lE i = true

def hasBarBetween (lo hi : Fin k) : Prop :=
  ∃ b : Fin m, (rec.entries lo).rank < (rec.bars b).rank ∧ (rec.bars b).rank < (rec.entries hi).rank

def validBarPair (lo hi : Fin k) : Prop :=
  (rec.entries lo).rank < (rec.entries hi).rank ∧ hasBarBetween rec lo hi

def inBarBetween (lB : Fin m → Bool) (lo hi : Fin k) : Prop :=
  ∃ b : Fin m, (rec.entries lo).rank < (rec.bars b).rank ∧
    (rec.bars b).rank < (rec.entries hi).rank ∧ lB b = true

/-- Pure-Dung attack relation of the 4-cycle Supersede Bar gadget. -/
def supAtt (lE : Fin k → Bool) (lB : Fin m → Bool) : SupVertex k → SupVertex k → Prop
  | .blocker, .act i => ¬ elig rec lE i
  | .blocker, .att lo hi => ¬ validBarPair rec lo hi ∨ inBarBetween rec lB lo hi
  | .act j, .act i =>
      j ≠ i ∧ (validBarPair rec i j ∨ (¬ validBarPair rec i j ∧ ¬ validBarPair rec j i))
  | .act i, .negAct j => i = j
  | .negAct i, .att lo _ => i = lo
  | .att lo hi, .act j => validBarPair rec lo hi ∧ hi = j
  | _, _ => False

def allVertices (k : Nat) : List (SupVertex k) :=
  .blocker ::
  (List.finRange k).map .act ++
  (List.finRange k).map .negAct ++
  (List.finRange k).flatMap (fun lo => (List.finRange k).map (fun hi => .att lo hi))

theorem mem_allVertices (k : Nat) (v : SupVertex k) : v ∈ allVertices k := by
  cases v with
  | blocker => simp [allVertices]
  | act i => simp [allVertices]
  | negAct i => simp [allVertices]
  | att lo hi => simp [allVertices]

noncomputable def supersedeDungAF (lE : Fin k → Bool) (lB : Fin m → Bool) :
    DungAF (SupVertex k) where
  vertices := allVertices k
  covers := mem_allVertices k
  att := supAtt rec lE lB
  decidableAtt := fun _ _ => Classical.propDecidable _

/-- Canonical extension induced by a legal ActiveChoice2 c. -/
def extOfChoice (lB : Fin m → Bool) (c : Option (Fin k)) : SupVertex k → Prop
  | .blocker => True
  | .act i => c = some i
  | .negAct i => c ≠ some i
  | .att lo hi => validBarPair rec lo hi ∧ ¬ inBarBetween rec lB lo hi ∧ c = some lo

/-- Direction 1: every legal ActiveChoice2 induces a Stable (hence Preferred) extension! -/
theorem extOfChoice_stable (lE : Fin k → Bool) (lB : Fin m → Bool)
    {c : Option (Fin k)} (hc : rec.ActiveChoice2 lE lB c) :
    (supersedeDungAF rec lE lB).Stable (extOfChoice rec lB c) := by
  constructor
  · -- ConflictFree
    intro x y hx hy ha
    cases x <;> cases y <;> simp only [supersedeDungAF, supAtt, extOfChoice] at hx hy ha
    · -- blocker -> act i
      subst hy
      exact ha ⟨hc.1, hc.2.1⟩
    · -- blocker -> att lo hi
      rcases ha with hnv | hin
      · exact hnv hy.1
      · exact hy.2.1 hin
    · -- act j -> act i
      rw [hx] at hy
      exact ha.1 (Option.some.inj hy)
    · -- act i -> negAct j
      subst ha
      exact hy hx
    · -- negAct i -> att lo hi
      subst ha
      exact hx hy.2.2
    · -- att lo hi -> act j
      cases ha.2
      have heq : _ = _ := Option.some.inj (hx.2.2.symm.trans hy)
      rw [heq] at hx
      exact Nat.lt_irrefl _ hx.1.1
  · -- Every omitted vertex is attacked by extOfChoice c
    intro x hx
    cases x with
    | blocker =>
      exact absurd trivial hx
    | act i =>
      change c ≠ some i at hx
      by_cases hel : elig rec lE i
      · -- Since entry i is eligible, ActiveChoice2 cannot be none!
        cases c with
        | none =>
          obtain ⟨w, hw⟩ := rec.exists_activeWinner_of_in lE lB ⟨i, hel⟩
          exact absurd hw (hc w)
        | some w =>
          have hne : w ≠ i := fun h => hx (congrArg some h)
          change rec.activeWinner2 lE lB w at hc
          by_cases hsup : rec.suppressed2 lE lB i
          · -- By dominance, w strictly dominates i via an IN bar -> downward attack act w -> act i!
            obtain ⟨b, hib, hbw, _⟩ := rec.activeWinner_dominates_suppressed lE lB hsup hc
            refine ⟨.act w, rfl, ?_⟩
            exact ⟨hne, Or.inl ⟨Nat.lt_trans hib hbw, ⟨b, hib, hbw⟩⟩⟩
          · -- Both i and w are Active winners!
            by_cases hvw : validBarPair rec i w
            · refine ⟨.act w, rfl, ⟨hne, Or.inl hvw⟩⟩
            · by_cases hwv : validBarPair rec w i
              · -- w < bar < i with NO IN bar between them -> att w i ∈ E attacks act i!
                have hnoin : ¬ inBarBetween rec lB w i := by
                  rintro ⟨b, hwb, hbi, hlb⟩
                  exact hc.2.2 ⟨b, i, hel.1, hwb, hbi, hlb, hel.2⟩
                exact ⟨.att w i, ⟨hwv, hnoin, rfl⟩, ⟨hwv, rfl⟩⟩
              · -- Same rank / unseparated clique -> act w -> act i!
                exact ⟨.act w, rfl, ⟨hne, Or.inr ⟨hvw, hwv⟩⟩⟩
      · exact ⟨.blocker, trivial, hel⟩
    | negAct i =>
      have hci : c = some i := Classical.byContradiction fun h => hx h
      exact ⟨.act i, hci, rfl⟩
    | att lo hi =>
      by_cases hok : validBarPair rec lo hi ∧ ¬ inBarBetween rec lB lo hi
      · have hne : c ≠ some lo := fun h => hx ⟨hok.1, hok.2, h⟩
        exact ⟨.negAct lo, hne, rfl⟩
      · have hblk : ¬ validBarPair rec lo hi ∨ inBarBetween rec lB lo hi := by
          by_cases hv : validBarPair rec lo hi
          · right; exact Classical.byContradiction fun hni => hok ⟨hv, hni⟩
          · left; exact hv
        exact ⟨.blocker, trivial, hblk⟩

/-- Helper: blocker has no attackers, so it belongs to every preferred extension. -/
private theorem preferred_contains_blocker (lE : Fin k → Bool) (lB : Fin m → Bool)
    {E : SupVertex k → Prop} (hE : (supersedeDungAF rec lE lB).Preferred E) :
    E .blocker := by
  let F := supersedeDungAF rec lE lB
  have hAdm : F.Admissible (DungAF.Insert E .blocker) := by
    refine ⟨F.conflict_free_insert hE.1.1 (by simp [F, supersedeDungAF, supAtt]) ?_ ?_, ?_⟩
    · intro y _ ha; cases y <;> simp [F, supersedeDungAF, supAtt] at ha
    · intro y hy ha
      -- If blocker attacked y ∈ E, E couldn't defend y since blocker has no attackers!
      obtain ⟨z, _, hz⟩ := hE.1.2 y hy .blocker ha
      cases z <;> simp [supersedeDungAF, supAtt] at hz
    · intro x hx y hy
      rcases hx with hxE | rfl
      · obtain ⟨z, hzE, hzy⟩ := hE.1.2 x hxE y hy
        exact ⟨z, Or.inl hzE, hzy⟩
      · cases y <;> simp [F, supersedeDungAF, supAtt] at hy
  exact hE.2 _ hAdm (fun _ hx => Or.inl hx) .blocker (Or.inr rfl)

/-- Helper: any conflict-free set contains at most one `act` vertex! -/
private theorem cf_at_most_one_act (lE : Fin k → Bool) (lB : Fin m → Bool)
    {E : SupVertex k → Prop} (hcf : (supersedeDungAF rec lE lB).ConflictFree E)
    {i j : Fin k} (hi : E (.act i)) (hj : E (.act j)) : i = j := by
  apply Classical.byContradiction
  intro hne
  by_cases hij : validBarPair rec i j
  · exact hcf (.act j) (.act i) hj hi ⟨Ne.symm hne, Or.inl hij⟩
  · by_cases hji : validBarPair rec j i
    · exact hcf (.act i) (.act j) hi hj ⟨hne, Or.inl hji⟩
    · exact hcf (.act i) (.act j) hi hj ⟨hne, Or.inr ⟨hji, hij⟩⟩

/-- Helper: any `att lo hi` in an admissible set forces `act lo` to be in the set! -/
private theorem adm_att_forces_act (lE : Fin k → Bool) (lB : Fin m → Bool)
    {E : SupVertex k → Prop} (hAdm : (supersedeDungAF rec lE lB).Admissible E)
    {lo hi : Fin k} (hatt : E (.att lo hi)) : E (.act lo) := by
  obtain ⟨z, hzE, hza⟩ := hAdm.2 (.att lo hi) hatt (.negAct lo) rfl
  cases z with
  | act a =>
    change a = lo at hza
    subst hza
    exact hzE
  | blocker => simp [supersedeDungAF, supAtt] at hza
  | negAct _ => simp [supersedeDungAF, supAtt] at hza
  | att _ _ => simp [supersedeDungAF, supAtt] at hza

/-- Helper: every `act w` in a preferred extension must be a true Active winner! -/
private theorem preferred_act_is_activeWinner (lE : Fin k → Bool) (lB : Fin m → Bool)
    {E : SupVertex k → Prop} (hE : (supersedeDungAF rec lE lB).Preferred E)
    {w : Fin k} (hw : E (.act w)) : rec.activeWinner2 lE lB w := by
  have hblk := preferred_contains_blocker rec lE lB hE
  have hel : elig rec lE w :=
    Classical.byContradiction fun hne => hE.1.1 .blocker (.act w) hblk hw hne
  refine ⟨hel.1, hel.2, ?_⟩
  intro hsup
  obtain ⟨y, hy⟩ := rec.exists_activeWinner_of_in lE lB ⟨w, hel⟩
  obtain ⟨b, hwb, hby, hlb⟩ := rec.activeWinner_dominates_suppressed lE lB hsup hy
  have hne : y ≠ w := fun h => by subst h; omega
  have hvy : validBarPair rec w y := ⟨Nat.lt_trans hwb hby, ⟨b, hwb, hby⟩⟩
  -- act y attacks act w, so E must contain an attacker z of act y!
  obtain ⟨z, hzE, hzy⟩ := hE.1.2 (.act w) hw (.act y) ⟨hne, Or.inl hvy⟩
  cases z with
  | blocker =>
    exact hzy ⟨hy.1, hy.2.1⟩
  | act u =>
    have huw : u = w := cf_at_most_one_act rec lE lB hE.1.1 hzE hw
    subst huw
    rcases hzy.2 with hwy | ⟨_, hnot⟩
    · exact Nat.lt_asymm hvy.1 hwy.1
    · exact hnot hvy
  | negAct _ =>
    simp [supersedeDungAF, supAtt] at hzy
  | att lo hi =>
    have hlo : E (.act lo) := adm_att_forces_act rec lE lB hE.1 hzE
    have hlow : lo = w := cf_at_most_one_act rec lE lB hE.1.1 hlo hw
    have hhi : hi = y := hzy.2
    rw [hlow, hhi] at hzE
    exact hE.1.1 .blocker (.att w y) hblk hzE (Or.inr ⟨b, hwb, hby, hlb⟩)

/-- Direction 2: every preferred extension of supersedeDungAF equals `extOfChoice c`
    for a unique legal `ActiveChoice2 c`! -/
theorem preferred_eq_extOfChoice (lE : Fin k → Bool) (lB : Fin m → Bool)
    {E : SupVertex k → Prop} (hE : (supersedeDungAF rec lE lB).Preferred E) :
    ∃ c : Option (Fin k), rec.ActiveChoice2 lE lB c ∧ ∀ v, E v ↔ extOfChoice rec lB c v := by
  classical
  let F := supersedeDungAF rec lE lB
  have hblk := preferred_contains_blocker rec lE lB hE
  by_cases hex : ∃ w, E (.act w)
  · obtain ⟨w, hw⟩ := hex
    have hwin := preferred_act_is_activeWinner rec lE lB hE hw
    have hExtStab := extOfChoice_stable rec lE lB (c := some w) hwin
    have hsub : DungAF.Subset E (extOfChoice rec lB (some w)) := by
      intro v hv
      cases v with
      | blocker => trivial
      | act i => exact congrArg some (cf_at_most_one_act rec lE lB hE.1.1 hv hw).symm
      | negAct i =>
        intro heq
        have hiw : w = i := Option.some.inj heq
        subst hiw
        exact hE.1.1 (.act w) (.negAct w) hw hv rfl
      | att lo hi =>
        have hlo := adm_att_forces_act rec lE lB hE.1 hv
        have hlow : lo = w := cf_at_most_one_act rec lE lB hE.1.1 hlo hw
        have hnb : ¬ (¬ validBarPair rec lo hi ∨ inBarBetween rec lB lo hi) :=
          fun hbad => hE.1.1 .blocker (.att lo hi) hblk hv hbad
        refine ⟨Classical.byContradiction fun h => hnb (Or.inl h),
          fun hin => hnb (Or.inr hin), congrArg some hlow.symm⟩
    have hsup := hE.2 _ (F.stable_preferred hExtStab).1 hsub
    exact ⟨some w, hwin, fun v => ⟨hsub v, hsup v⟩⟩
  · -- No `act` vertex in E: prove no activeWinner2 can exist!
    have hnone : rec.ActiveChoice2 lE lB none := by
      intro y hy
      -- No att can be in E (else its act lo would be in E).
      have hnoatt : ∀ lo hi, ¬ E (.att lo hi) :=
        fun lo hi h => hex ⟨lo, adm_att_forces_act rec lE lB hE.1 h⟩
      -- negAct y cannot be in E (else E would defend it by attacking act y, impossible!).
      have hnoneg : ¬ E (.negAct y) := by
        intro hny
        obtain ⟨z, hzE, hzy⟩ := hE.1.2 (.negAct y) hny (.act y) rfl
        cases z with
        | blocker => exact hzy ⟨hy.1, hy.2.1⟩
        | act u => exact hex ⟨u, hzE⟩
        | negAct _ => simp [supersedeDungAF, supAtt] at hzy
        | att lo hi => exact hnoatt lo hi hzE
      -- Since E contains only `blocker` and `negAct i` (with i ≠ y), E is a subset of
      -- `extOfChoice rec lB (some y)`, which is Stable (hence Admissible)!
      have hSubY : DungAF.Subset E (extOfChoice rec lB (some y)) := by
        intro v hv
        cases v with
        | blocker => trivial
        | act u => exact absurd ⟨u, hv⟩ hex
        | negAct i =>
          intro heq
          have hyi : y = i := Option.some.inj heq
          subst hyi
          exact hnoneg hv
        | att lo hi => exact absurd hv (hnoatt lo hi)
      have hAdmY := (F.stable_preferred (extOfChoice_stable rec lE lB (c := some y) hy)).1
      exact hex ⟨y, hE.2 _ hAdmY hSubY (.act y) rfl⟩
    have hExtStab := extOfChoice_stable rec lE lB (c := none) hnone
    have hsub : DungAF.Subset E (extOfChoice rec lB none) := by
      intro v hv
      cases v with
      | blocker => trivial
      | act i => exact absurd ⟨i, hv⟩ hex
      | negAct _ => intro h; cases h
      | att lo hi => exact absurd ⟨lo, adm_att_forces_act rec lE lB hE.1 hv⟩ hex
    have hsup := hE.2 _ (F.stable_preferred hExtStab).1 hsub
    exact ⟨none, hnone, fun v => ⟨hsub v, hsup v⟩⟩

/-- Headline Unconditional 4-Cycle Theorem: Preferred extensions of the pure-Dung
    4-cycle Supersede Bar gadget are in exact bijection with legal `ActiveChoice2`s
    (zero odd cycles, zero exhaustiveness E hypothesis, automatic dormant-and-revive!). -/
theorem supersede_dung_preferred_iff_active_choice (lE : Fin k → Bool) (lB : Fin m → Bool)
    (E : SupVertex k → Prop) :
    (supersedeDungAF rec lE lB).Preferred E ↔
      ∃ c : Option (Fin k), rec.ActiveChoice2 lE lB c ∧ ∀ v, E v ↔ extOfChoice rec lB c v := by
  constructor
  · exact preferred_eq_extOfChoice rec lE lB
  · rintro ⟨c, hc, hiff⟩
    have hStab := extOfChoice_stable rec lE lB hc
    have hPref := (supersedeDungAF rec lE lB).stable_preferred hStab
    have heq : E = extOfChoice rec lB c := funext fun v => propext (hiff v)
    simpa [heq] using hPref

/-- Full 3-valued sceptical preferred acceptance on `supersedeDungAF` coincides identically
    with `ActiveChoice2` selection on every entry `act i`! -/
theorem theorem3_supersede_sceptical_preferred (lE : Fin k → Bool) (lB : Fin m → Bool)
    (i : Fin k) :
    ((supersedeDungAF rec lE lB).sceptPrefIn (.act i) ↔
      ∀ c, rec.ActiveChoice2 lE lB c → c = some i) ∧
    ((supersedeDungAF rec lE lB).sceptPrefOut (.act i) ↔
      ∀ c, rec.ActiveChoice2 lE lB c → c ≠ some i) := by
  let F := supersedeDungAF rec lE lB
  constructor
  · constructor
    · intro hIn c hc
      exact hIn (extOfChoice rec lB c) (F.stable_preferred (extOfChoice_stable rec lE lB hc))
    · intro hall E hE
      obtain ⟨c, hc, hiff⟩ := preferred_eq_extOfChoice rec lE lB hE
      exact (hiff (.act i)).mpr (hall c hc)
  · constructor
    · intro hOut c hc hci
      have hStab := extOfChoice_stable rec lE lB hc
      obtain ⟨y, hyE, hyatt⟩ := hOut (extOfChoice rec lB c) (F.stable_preferred hStab)
      exact hStab.1 y (.act i) hyE hci hyatt
    · intro hnone E hE
      obtain ⟨c, hc, hiff⟩ := preferred_eq_extOfChoice rec lE lB hE
      have hStab := extOfChoice_stable rec lE lB hc
      obtain ⟨y, hyE, hyatt⟩ := hStab.2 (.act i) (hnone c hc)
      exact ⟨y, (hiff y).mpr hyE, hyatt⟩

end SupersedeDung
end Decaf
