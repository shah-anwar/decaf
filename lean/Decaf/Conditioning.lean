import Decaf.Soundness

namespace Decaf

namespace Framework

variable {n : Nat} (F : Framework n)

/-- The hubs omitted from the reduced macro-graph have a singleton
per-hub choice list. -/
def D0 (v : F.Vertex) : Prop :=
  F.isHub v = true ∧ ∃ c, F.runChoices F.emptySet F.emptyWorld v = [c]

def fixed (K : F.HubSet) (v : F.Vertex) : Prop := K v ∨ F.D0 v

theorem fixed_hub {K : F.HubSet} (hK : ∀ v, K v → F.isHub v = true)
    {v} (h : F.fixed K v) : F.isHub v = true :=
  h.elim (hK v) And.left

end Framework

variable {n : Nat} {F : Framework n}

/-- A trace of actual wires. Deleted vertices are absent, and a vertex in
the stop set can occur only as the final vertex. -/
inductive Path (F : Framework n) (deleted stop : F.HubSet) :
    F.Vertex → F.Vertex → List F.Wire → Prop where
  | empty {v} : ¬ deleted v → Path F deleted stop v v []
  | cons {v t rest} (e : F.Wire) : e.source = v → ¬ deleted v → ¬ stop v →
      Path F deleted stop e.head t rest → Path F deleted stop v t (e :: rest)

namespace Path

variable {D K : F.HubSet} {u v w : F.Vertex} {p q : List F.Wire}

theorem source_live (h : Path F D K u v p) : ¬ D u := by
  cases h <;> assumption

theorem target_live (h : Path F D K u v p) : ¬ D v := by
  induction h <;> assumption

theorem source_lt (h : Path F D K u v p) (hn : p ≠ []) : u.val < v.val := by
  induction h with
  | empty => exact False.elim (hn rfl)
  | @cons _ _ rest e he _ _ hr ih =>
    have hl := F.tail_lt e.index
    change e.source.val < e.head.val at hl
    rw [he] at hl
    by_cases hnil : rest = []
    · rw [hnil] at hr
      cases hr
      exact hl
    · exact Nat.lt_trans hl (ih hnil)

theorem source_le (h : Path F D K u v p) : u.val ≤ v.val := by
  by_cases hn : p = []
  · subst p
    cases h
    exact Nat.le_refl _
  · exact Nat.le_of_lt (h.source_lt hn)

theorem source_unstopped (h : Path F D K u v p) (hn : p ≠ []) : ¬ K u := by
  cases h with
  | empty => exact False.elim (hn rfl)
  | cons => assumption

theorem weakenStop {K' : F.HubSet} (h : Path F D K u v p)
    (hs : ∀ a, K' a → K a) : Path F D K' u v p := by
  induction h with
  | empty hv => exact .empty hv
  | cons e he hd hk _ ih => exact .cons e he hd (fun h => hk (hs _ h)) ih

theorem join (hp : Path F D K u v p) (hq : Path F D K v w q) :
    Path F D K u w (p ++ q) := by
  induction hp with
  | empty _ => exact hq
  | cons e he hd hk _ ih => exact .cons e he hd hk (ih hq)

theorem step (e : F.Wire) (hd : ¬ D e.source) (hk : ¬ K e.source) (hh : ¬ D e.head) :
    Path F D K e.source e.head [e] :=
  .cons e rfl hd hk (.empty hh)

theorem single_from {e : F.Wire} (h : Path F D K u v [e]) : e.source = u ∧ e.head = v := by
  cases h with
  | cons _ he _ _ hr =>
    cases hr
    exact ⟨he, rfl⟩

/-- Membership in the vertex sequence of a trace. -/
def Visits (u : F.Vertex) (p : List F.Wire) (x : F.Vertex) : Prop :=
  x = u ∨ ∃ e ∈ p, e.head = x

theorem visits_ends (h : Path F D K u v p) : Visits u p v := by
  induction h with
  | empty => exact Or.inl rfl
  | cons e _ _ _ _ ih =>
    rcases ih with hh | ⟨a, ha, hh⟩
    · exact Or.inr ⟨e, by simp, hh.symm⟩
    · exact Or.inr ⟨a, by simp [ha], hh⟩

theorem suffix (h : Path F D K u v p) {x : F.Vertex} (hx : Visits u p x) :
    ∃ q, Path F D K x v q := by
  induction h with
  | empty =>
    rcases hx with rfl | ⟨_, he, _⟩
    · exact ⟨[], .empty (by assumption)⟩
    · simp at he
  | cons e he hd hk hr ih =>
    rcases hx with rfl | ⟨a, ha, hh⟩
    · exact ⟨_, .cons e he hd hk hr⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, hh ▸ hr⟩
      · exact ih (Or.inr ⟨a, ha, hh⟩)

theorem visits_stopped (h : Path F D K u v p) {x : F.Vertex} (hx : Visits u p x)
    (hk : K x) : x = v := by
  obtain ⟨q, hq⟩ := h.suffix hx
  have he : q = [] := Classical.byContradiction fun hn => hq.source_unstopped hn hk
  subst q
  cases hq
  rfl

theorem split_last (h : Path F D K u v p) (hn : p ≠ []) :
    ∃ (e : F.Wire) (q : List F.Wire), e.head = v ∧ p = q ++ [e] ∧
      ¬ K e.source ∧ Path F D K u e.source q := by
  induction h with
  | empty => exact False.elim (hn rfl)
  | cons e he hd hk hr ih =>
    rename_i rest
    by_cases hz : rest = []
    · subst rest
      cases hr
      exact ⟨e, [], rfl, rfl, he.symm ▸ hk, he.symm ▸ Path.empty hd⟩
    · obtain ⟨f, q, hhead, hl, hs, hq⟩ := ih hz
      exact ⟨f, e :: q, hhead, by simp [hl], hs, .cons e he hd hk hq⟩

end Path

/-- Definition 10. Both clauses quantify over paths of the reduced
multigraph. The hub-only field records the type of conditioning sets. -/
structure IsConditioningSet (F : Framework n) (K : F.HubSet) : Prop where
  hubOnly : ∀ v, K v → F.isHub v = true
  unique : ∀ {u v p q}, F.isHub u = true → ¬ K u →
    Path F F.D0 K u v p → Path F F.D0 K u v q → p = q
  confined : ∀ {u v w p q}, F.isHub u = true → ¬ K u → K v →
    Path F F.D0 K u v p → Path F F.D0 K u w q → Path.Visits u p w

def IsReadOnce (F : Framework n) : Prop := IsConditioningSet F F.emptySet

def forkSet (F : Framework n) (u : F.Vertex) : Prop :=
  F.isHub u = true ∧ ∃ v p q,
    Path F F.D0 F.emptySet u v p ∧ Path F F.D0 F.emptySet u v q ∧ p ≠ q

theorem forkSet_is_conditioning_set (F : Framework n) : IsConditioningSet F (forkSet F) := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro u v p q hh hn hp hq
    exact Classical.byContradiction fun hne => hn ⟨hh, v, p, q,
      hp.weakenStop (fun _ hf => False.elim hf), hq.weakenStop (fun _ hf => False.elim hf), hne⟩
  · intro u v w p q hh hn hf hp _
    obtain ⟨_, z, r, s, hr, hs, hne⟩ := hf
    have h := hp.weakenStop (K' := F.emptySet) (fun _ hf => False.elim hf)
    exact False.elim (hn ⟨hh, z, p ++ r, p ++ s, h.join hr, h.join hs,
      fun he => hne (List.append_cancel_left he)⟩)

namespace Framework

variable (F : Framework n)

def Up (K : F.HubSet) (v u : F.Vertex) : Prop :=
  ¬ F.fixed K u ∧ ∃ p, Path F F.D0 K u v p

theorem wire_unique_from_tree (hF : WellFormed F) {u : F.Vertex} (hu : F.isHub u = false)
    {e f : F.Wire} (he : e.source = u) (hf : f.source = u) : e = f := by
  have h := hF.channel u hu
  simp only [outgoing, List.length_map] at h
  have hm := (F.mem_wiresFrom e u).mpr he
  have hn := (F.mem_wiresFrom f u).mpr hf
  cases hw : F.wiresFrom u with
  | nil => simp [hw] at hm
  | cons a as =>
    have hz : as = [] := by
      have hl : as.length = 0 := by simp only [hw, List.length_cons] at h; omega
      exact List.length_eq_zero_iff.mp hl
    simp [hw, hz] at hm hn
    exact hm.trans hn.symm

theorem path_unique (hF : WellFormed F) {K : F.HubSet} (hK : IsConditioningSet F K)
    {u v : F.Vertex} (hu : ¬ F.fixed K u) {p q}
    (hp : Path F F.D0 K u v p) (hq : Path F F.D0 K u v q) : p = q := by
  cases hh : F.isHub u with
  | true => exact hK.unique hh (fun hk => hu (Or.inl hk)) hp hq
  | false =>
    cases hp with
    | empty =>
      by_cases hn : q = []
      · exact hn.symm
      · have hg := hq.source_lt hn
        omega
    | cons e he hd hk hr =>
      cases hq with
      | empty =>
        have hl := F.tail_lt e.index
        have hle := hr.source_le
        change e.source.val < e.head.val at hl
        rw [he] at hl
        omega
      | cons f hf _ _ hs =>
        have hef := F.wire_unique_from_tree hF hh he hf
        subst f
        congr 1
        by_cases hkh : K e.head
        · have hempty {r} (h : Path F F.D0 K e.head v r) : r = [] :=
            Classical.byContradiction fun hn => h.source_unstopped hn hkh
          exact (hempty hr).trans (hempty hs).symm
        · have hhead : F.isHub e.head = true := by
            have hh' := hF.crosses e.head e.index
            change F.isHub e.source = !F.isHub e.head at hh'
            rw [he, hh] at hh'
            cases ht : F.isHub e.head
            · simp only [ht] at hh'
              exact False.elim (Bool.noConfusion hh')
            · rfl
          exact hK.unique hhead hkh hr hs

theorem confined_from_tree (hF : WellFormed F) {K : F.HubSet} (hK : IsConditioningSet F K)
    {u v w : F.Vertex} (hu : ¬ F.fixed K u) (hv : K v) {p q}
    (hp : Path F F.D0 K u v p) (hq : Path F F.D0 K u w q) : Path.Visits u p w := by
  cases hh : F.isHub u with
  | true => exact hK.confined hh (fun hk => hu (Or.inl hk)) hv hp hq
  | false =>
    cases hp with
    | empty => exact False.elim (hu (Or.inl hv))
    | cons e he hd hk hr =>
      cases hq with
      | empty => exact Or.inl rfl
      | cons f hf _ _ hs =>
        have hef := F.wire_unique_from_tree hF hh he hf
        subst f
        by_cases hkh : K e.head
        · have hempty : _ = [] := Classical.byContradiction fun hn => hs.source_unstopped hn hkh
          rw [hempty] at hs
          cases hs
          exact Or.inr ⟨e, List.mem_cons_self, rfl⟩
        · have hhead : F.isHub e.head = true := by
            have hh' := hF.crosses e.head e.index
            change F.isHub e.source = !F.isHub e.head at hh'
            rw [he, hh] at hh'
            cases ht : F.isHub e.head
            · simp only [ht] at hh'
              exact False.elim (Bool.noConfusion hh')
            · rfl
          rcases hK.confined hhead hkh hv hr hs with he' | ⟨a, ha, hh'⟩
          · exact Or.inr ⟨e, List.mem_cons_self, he'.symm⟩
          · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, hh'⟩

end Framework

/-- Appendix A.5. Incoming branches have disjoint upstream regions, and
those regions exhaust the proper upstream region of the destination. -/
theorem lemma_A5_independence (hF : WellFormed F) {K : F.HubSet}
    (hK : IsConditioningSet F K) {v : F.Vertex} (hv : ¬ F.D0 v) :
    (∀ (e f : F.Wire), e.head = v → f.head = v → e ≠ f →
      ¬ F.fixed K e.source → ¬ F.fixed K f.source →
      e.source ≠ f.source ∧ ∀ u, F.Up K e.source u → ¬ F.Up K f.source u) ∧
    (∀ u, F.Up K v u ∧ u ≠ v ↔ ∃ e : F.Wire,
      e.head = v ∧ ¬ F.fixed K e.source ∧ F.Up K e.source u) := by
  have extend (e : F.Wire) (he : e.head = v) (hs : ¬ F.fixed K e.source) {u p}
      (hp : Path F F.D0 K u e.source p) : Path F F.D0 K u v (p ++ [e]) := by
    apply hp.join
    have hz := Path.step e (D := F.D0) (K := K) (fun h => hs (Or.inr h))
      (fun h => hs (Or.inl h)) (he.symm ▸ hv)
    exact he ▸ hz
  refine ⟨?_, ?_⟩
  · intro e f he hf hef hs ht
    have disjoint (u) (hu : F.Up K e.source u) (hu' : F.Up K f.source u) : False := by
      obtain ⟨hul, p, hp⟩ := hu
      obtain ⟨_, q, hq⟩ := hu'
      have hm := F.path_unique hF hK hul (extend e he hs hp) (extend f hf ht hq)
      have hm' := congrArg List.reverse hm
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.cons.injEq] at hm'
      exact hef hm'.1
    refine ⟨?_, disjoint⟩
    intro hz
    have ha : F.Up K e.source e.source := ⟨hs, [], .empty (fun h => hs (Or.inr h))⟩
    exact disjoint e.source ha (by rw [← hz]; exact ha)
  · intro u
    constructor
    · rintro ⟨⟨hu, p, hp⟩, hne⟩
      have hn : p ≠ [] := by
        intro he
        subst p
        cases hp
        exact hne rfl
      obtain ⟨e, q, he, _, hk, hq⟩ := hp.split_last hn
      exact ⟨e, he, fun h => h.elim hk hq.target_live, hu, q, hq⟩
    · rintro ⟨e, he, hs, hu, p, hp⟩
      have hv' := extend e he hs hp
      refine ⟨⟨hu, _, hv'⟩, ?_⟩
      have hlt := hv'.source_lt (by simp)
      intro hz
      rw [hz] at hlt
      omega

/-- Appendix A.7. Cut feasibility regions are disjoint and any upstream
region they intersect lies entirely within the same feasibility region. -/
theorem lemma_A7_separation (hF : WellFormed F) {K : F.HubSet}
    (hK : IsConditioningSet F K) :
    (∀ {h h' u}, K h → K h' → F.Up K h u → F.Up K h' u → h = h') ∧
    (∀ {v h u}, ¬ F.fixed K v → K h → F.Up K h u → F.Up K v u →
      F.Up K h v ∧ ∀ x, F.Up K v x → F.Up K h x) := by
  constructor
  · rintro h h' u hk hk' ⟨hu, p, hp⟩ ⟨_, q, hq⟩
    exact (hp.visits_stopped (F.confined_from_tree hF hK hu hk hp hq) hk').symm
  · rintro v h u hv hk ⟨hu, p, hp⟩ ⟨_, q, hq⟩
    obtain ⟨r, hr⟩ := hp.suffix (F.confined_from_tree hF hK hu hk hp hq)
    refine ⟨⟨hv, r, hr⟩, ?_⟩
    rintro x ⟨hx, s, hs⟩
    exact ⟨hx, s ++ r, hs.join hr⟩

/-- Seeds are hubs whose distinct first wires reconverge. A hub is also
forced when one wire reaches a forced hub and another wire survives. -/
inductive minConditioningSet (F : Framework n) : F.HubSet where
  | fork {u v : F.Vertex} {e₁ e₂ : F.Wire} {p₁ p₂}
      (hub : F.isHub u = true) (live : ¬ F.D0 u) (different : e₁ ≠ e₂)
      (left : Path F F.D0 F.emptySet u v (e₁ :: p₁))
      (right : Path F F.D0 F.emptySet u v (e₂ :: p₂)) : minConditioningSet F u
  | branch {u h : F.Vertex} {e₁ e₂ : F.Wire} {p₁}
      (hub : F.isHub u = true) (live : ¬ F.D0 u) (forced : minConditioningSet F h)
      (different : e₁ ≠ e₂) (path : Path F F.D0 F.emptySet u h (e₁ :: p₁))
      (source : e₂.source = u) (target : ¬ F.D0 e₂.head) : minConditioningSet F u

private theorem hub_of_different_wires (hF : WellFormed F) {u : F.Vertex}
    {e f : F.Wire} (he : e.source = u) (hf : f.source = u) (hne : e ≠ f) :
    F.isHub u = true :=
  Bool.eq_true_of_ne_false (fun hu => hne (F.wire_unique_from_tree hF hu he hf))

private theorem min_paths_unique (hF : WellFormed F) {u v : F.Vertex} {p q}
    (hp : Path F F.D0 (minConditioningSet F) u v p)
    (hq : Path F F.D0 (minConditioningSet F) u v q) : p = q := by
  induction hp generalizing q with
  | empty =>
    by_cases hn : q = []
    · exact hn.symm
    · have hlt := hq.source_lt hn
      omega
  | cons e he live outside tail ih =>
    cases hq with
    | empty =>
      have hle := tail.source_le
      have hlt := F.tail_lt e.index
      change e.source.val < e.head.val at hlt
      rw [he] at hlt
      omega
    | cons f hf _ _ rest =>
      by_cases same : e = f
      · cases same
        exact congrArg (List.cons e) (ih rest)
      · have left := Path.cons e he live outside tail
        have right := Path.cons f hf live outside rest
        exact False.elim (outside (.fork (hub_of_different_wires hF he hf same) live same
          (left.weakenStop (fun _ h => False.elim h))
          (right.weakenStop (fun _ h => False.elim h))))

private theorem min_paths_confined (hF : WellFormed F) {u v w : F.Vertex} {p q}
    (hv : minConditioningSet F v)
    (hp : Path F F.D0 (minConditioningSet F) u v p)
    (hq : Path F F.D0 (minConditioningSet F) u w q) : Path.Visits u p w := by
  induction hp generalizing w q with
  | empty =>
    have he : q = [] := Classical.byContradiction fun hn => hq.source_unstopped hn hv
    subst q
    cases hq
    exact Or.inl rfl
  | cons e he live outside tail ih =>
    cases hq with
    | empty => exact Or.inl rfl
    | cons f hf _ _ rest =>
      by_cases same : e = f
      · cases same
        rcases ih hv rest with hh | ⟨g, hg, hh⟩
        · exact Or.inr ⟨e, List.mem_cons_self, hh.symm⟩
        · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hh⟩
      · have left := Path.cons e he live outside tail
        exact False.elim (outside (.branch (hub_of_different_wires hF he hf same) live hv
          same (left.weakenStop (fun _ h => False.elim h)) hf rest.source_live))

theorem minConditioningSet_is_conditioning_set (hF : WellFormed F) :
    IsConditioningSet F (minConditioningSet F) where
  hubOnly := fun _ h => by cases h <;> assumption
  unique := fun _ _ hp hq => min_paths_unique hF hp hq
  confined := fun _ _ hv hp hq => min_paths_confined hF hv hp hq

/-- Traverse the path up to its first stop, or keep the full path if
there is no stop. -/
private theorem Path.firstStop {D : F.HubSet} {u v : F.Vertex} {p : List F.Wire}
    (h : Path F D F.emptySet u v p) (K : F.HubSet) :
    (¬ K v ∧ Path F D K u v p) ∨ ∃ w q, K w ∧ Path F D K u w q := by
  classical
  induction h with
  | @empty v live =>
    by_cases hk : K v
    · exact Or.inr ⟨_, [], hk, .empty live⟩
    · exact Or.inl ⟨hk, .empty live⟩
  | @cons u _ _ e he live _ _ ih =>
    by_cases hk : K u
    · exact Or.inr ⟨u, [], hk, .empty live⟩
    · rcases ih with ⟨hv, tail⟩ | ⟨w, q, hw, tail⟩
      · exact Or.inl ⟨hv, .cons e he live hk tail⟩
      · exact Or.inr ⟨w, e :: q, hw, .cons e he live hk tail⟩

private theorem Path.firstStop_cons {D K : F.HubSet} {u v : F.Vertex}
    {e : F.Wire} {p : List F.Wire} (hu : ¬ K u)
    (h : Path F D F.emptySet u v (e :: p)) :
    (¬ K v ∧ Path F D K u v (e :: p)) ∨ ∃ w q, K w ∧ Path F D K u w (e :: q) := by
  cases h with
  | cons e he live _ tail =>
    rcases tail.firstStop K with ⟨hv, tail⟩ | ⟨w, q, hw, tail⟩
    · exact Or.inl ⟨hv, .cons e he live hu tail⟩
    · exact Or.inr ⟨w, q, hw, .cons e he live hu tail⟩

/-- A path that hits a conditioning set must take the only surviving
first wire, including its occurrence index. -/
private theorem first_wire_eq_of_hit {K : F.HubSet} (hK : IsConditioningSet F K)
    {u v : F.Vertex} {e f : F.Wire} {p : List F.Wire}
    (hub : F.isHub u = true) (outside : ¬ K u) (hit : K v)
    (hp : Path F F.D0 K u v (e :: p)) (hf : f.source = u) (live : ¬ F.D0 f.head) :
    e = f := by
  have step : Path F F.D0 K u f.head [f] := .cons f hf hp.source_live outside (.empty live)
  have visits := hK.confined hub outside hit hp step
  obtain ⟨suffix, tail⟩ := hp.suffix visits
  have alt : Path F F.D0 K u v (f :: suffix) := .cons f hf hp.source_live outside tail
  exact (List.cons.inj (hK.unique hub outside hp alt)).1

theorem minConditioningSet_subset {K : F.HubSet} (hK : IsConditioningSet F K) :
    ∀ u, minConditioningSet F u → K u := by
  intro u h
  induction h with
  | fork hub live different left right =>
    apply Classical.byContradiction
    intro outside
    rcases left.firstStop_cons (K := K) outside with ⟨_, l⟩ | ⟨_, _, hit, path⟩
    · rcases right.firstStop_cons outside with ⟨_, r⟩ | ⟨_, _, hit, r⟩
      · exact different (List.cons.inj (hK.unique hub outside l r)).1
      · cases l with
        | cons _ source _ _ tail =>
          exact different (first_wire_eq_of_hit hK hub outside hit r source tail.source_live).symm
    · cases right with
      | cons _ source _ _ tail =>
        exact different (first_wire_eq_of_hit hK hub outside hit path source tail.source_live)
  | branch hub _ _ different path source live ih =>
    apply Classical.byContradiction
    intro outside
    rcases path.firstStop_cons outside with ⟨unhit, _⟩ | ⟨_, _, hit, first⟩
    · exact unhit ih
    · exact different (first_wire_eq_of_hit hK hub outside hit first source live)

theorem minConditioningSet_subset_forkSet : ∀ u, minConditioningSet F u → forkSet F u :=
  minConditioningSet_subset (forkSet_is_conditioning_set F)

end Decaf

