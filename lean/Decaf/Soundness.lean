import Decaf.Semantics

namespace Decaf

open Label

namespace Framework

variable {n : Nat} (F : Framework n)

theorem emitter_sound {v : F.Vertex} {cs : List (Choice (F.arity v))} {c}
    (hc : c ∈ cs) : inGamma (F.resolvedEmitter v c) (F.runEmitter v cs) := by
  have hn : cs ≠ [] := fun he => by simp [he] at hc
  exact (HubTemplate.label_exact .all hn _ _).mpr
    ⟨c, hc, F.emitterMap v, fun x => (inGamma_ofBool _ _).mpr rfl, rfl⟩

theorem feed_sound {v : F.Vertex} (p : Feed F.arity v)
    (choice : (s : Prior v) → Choice (F.arity s.val))
    (cs : (s : Prior v) → List (Choice (F.arity s.val))) (u : Nat → Bool)
    (h : ∀ s ∈ p.sources, choice s ∈ cs s) :
    inGamma (F.resolveFeed p choice u) (F.runFeed p cs) := by
  cases p with
  | emitter s =>
    exact (inGamma_complement _ _).mpr (F.emitter_sound (h s (by simp [Feed.sources])))
  | hubGate q s ss beta =>
    have hc := h s (by simp [Feed.sources])
    have hn : cs s ≠ [] := fun he => by simp [he] at hc
    apply (inGamma_complement _ _).mpr
    apply (HubTemplate.label_exact q hn _ _).mpr
    refine ⟨choice s, hc, _, ?_, rfl⟩
    intro x
    split
    · exact (inGamma_ofBool _ _).mpr rfl
    · trivial
    · rename_i j _
      exact F.emitter_sound (h (ss.get j) (by
        simp only [Feed.sources, List.mem_cons]
        exact Or.inr (List.get_mem ss j)))
  | dependencyGate g =>
    apply (inGamma_complement _ _).mpr
    exact (g.label_exact_on _ _).mpr ⟨_, fun s hs => F.emitter_sound (h s hs), rfl⟩

theorem emitter_refines {v : F.Vertex} {cs ds : List (Choice (F.arity v))}
    (hc : cs ≠ []) (hd : ds ≠ []) (h : ∀ c ∈ cs, c ∈ ds) :
    refines (F.runEmitter v cs) (F.runEmitter v ds) :=
  HubTemplate.label_refines .all hc hd h (fun _ => refines_refl _)

theorem feed_refines {v : F.Vertex} (p : Feed F.arity v)
    (cs ds : (s : Prior v) → List (Choice (F.arity s.val)))
    (h : ∀ s ∈ p.sources, cs s ≠ [] ∧ ds s ≠ [] ∧ ∀ c ∈ cs s, c ∈ ds s) :
    refines (F.runFeed p cs) (F.runFeed p ds) := by
  cases p with
  | emitter s =>
    obtain ⟨hn, hd, hs⟩ := h s (by simp [Feed.sources])
    exact refines_complement (F.emitter_refines hn hd hs)
  | hubGate q s ss beta =>
    obtain ⟨hn, hd, hs⟩ := h s (by simp [Feed.sources])
    apply refines_complement
    apply HubTemplate.label_refines q hn hd hs
    intro x
    cases he : beta x with
    | constant b => exact refines_refl _
    | undefined => exact refines_refl _
    | emitter j =>
      obtain ⟨hj, hk, hl⟩ := h (ss.get j) (by
        simp only [Feed.sources, List.mem_cons]
        exact Or.inr (List.get_mem ss j))
      exact F.emitter_refines hj hk hl
  | dependencyGate g =>
    apply refines_complement
    apply g.label_refines_on
    intro s hs
    obtain ⟨hn, hd, he⟩ := h s hs
    exact F.emitter_refines hn hd he

theorem tree_refines (T : ReplyTree) {i j : T.Input → Label}
    (h : ∀ p, refines (i p) (j p)) (x : T.Vertex) :
    refines (T.groundedTree i x) (T.groundedTree j x) := by
  intro b hb
  obtain ⟨vs, r, hv, he⟩ := (lemma_A2_trees T i x b).mp hb
  exact (lemma_A2_trees T j x b).mpr ⟨vs, r, fun p => h p _ (hv p), he⟩

theorem tree_source_hub (hF : WellFormed F) {v : F.Vertex} {t : TreeNode F.arity v}
    (ht : F.node v = .tree t) (p : t.tree.Input) (s : Prior v)
    (hs : s ∈ (t.feed p).sources) : F.isHub s.val = true := by
  have hmem : s ∈ F.incoming v := by
    simp only [incoming, ht, Node.incoming, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨p, hs⟩
  obtain ⟨e, he⟩ := List.get_of_mem hmem
  have hh := hF.crosses v e
  have htail : F.tail e = s.val := congrArg Subtype.val he
  rw [htail] at hh
  simpa [isHub, ht, Node.isHub] using hh

theorem assignment_sound_prefix (hF : WellFormed F) (K : F.HubSet) (w : F.World)
    (a : F.Assignment) (hfix : ∀ v, K v → a.choice v = w v)
    (v : F.Vertex) (hvalid : ∀ s, s.val < v.val → ¬ K s → F.allows a s (a.choice s)) :
    (∀ c, F.allows a v c → c ∈ F.runChoices K w v ∨ F.isHub v = false) ∧
    (∀ idx, inGamma (F.resolvedAt a v idx) ((F.runAt K w v).label idx)) := by
  classical
  cases he : F.node v with
  | hub h =>
    refine ⟨?_, ?_⟩
    · intro c hc
      left
      rw [F.runChoices_hub he, Hub.mem_choices]
      simp only [allows, he] at hc
      apply Hub.all_subset_W _ _ hc
      · intro x
        exact (assignment_sound_prefix hF K w a hfix (h.options x).val
          (fun s hs => hvalid s (Nat.lt_trans hs (h.options x).property))).2 0
      · cases hx : h.exhaustive with
        | none => rfl
        | some e => exact (assignment_sound_prefix hF K w a hfix e.val
          (fun s hs => hvalid s (Nat.lt_trans hs e.property))).2 0
    · intro idx
      rw [runAt, he]
      trivial
  | tree t =>
    refine ⟨fun _ _ => Or.inr (by simp [isHub, he, Node.isHub]), ?_⟩
    intro idx
    by_cases hi : idx < t.tree.size
    · let x : t.tree.Vertex := ⟨idx, hi⟩
      change inGamma (F.resolvedAt a v x.val) ((F.runAt K w v).label x.val)
      rw [F.resolvedAt_tree a he, F.runAt_tree he]
      apply (lemma_A2_trees _ _ _ _).mpr
      refine ⟨F.resolvedInputs a t, (fun y => a.orientation v y.val), ?_, rfl⟩
      intro p
      apply F.feed_sound
      intro s hs
      by_cases hk : K s.val
      · simp [readChoices, hk, hfix s.val hk]
      · simp only [readChoices, hk, ite_false]
        have ih := (assignment_sound_prefix hF K w a hfix s.val
          (fun z hz => hvalid z (Nat.lt_trans hz s.property))).1 _
          (hvalid s.val s.property hk)
        exact ih.resolve_right (fun hf => by
          have hh := F.tree_source_hub hF he p s hs
          rw [hf] at hh
          contradiction)
    · rw [runAt, he]
      simp [runNode, hi, inGamma]
termination_by v.val
decreasing_by all_goals first | exact (h.options _).property | exact e.property | exact s.property

theorem assignment_sound_at (hF : WellFormed F) (K : F.HubSet) (w : F.World)
    (a : F.Assignment) (hfix : ∀ v, K v → a.choice v = w v)
    (hvalid : ∀ v, ¬ K v → F.allows a v (a.choice v)) (v : F.Vertex) :
    (∀ c, F.allows a v c → c ∈ F.runChoices K w v ∨ F.isHub v = false) ∧
    (∀ idx, inGamma (F.resolvedAt a v idx) ((F.runAt K w v).label idx)) :=
  F.assignment_sound_prefix hF K w a hfix v (fun s _ => hvalid s)

theorem run_refines_at (hF : WellFormed F) (K : F.HubSet) (w : F.World)
    (hw : F.admissibleWorld K w) (v : F.Vertex) :
    (∀ c ∈ F.runChoices K w v, c ∈ F.runChoices F.emptySet F.emptyWorld v) ∧
    (∀ idx, refines ((F.runAt K w v).label idx) ((F.runAt F.emptySet F.emptyWorld v).label idx)) := by
  classical
  cases he : F.node v with
  | hub h =>
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [F.runChoices_hub he, Hub.mem_choices] at hc ⊢
      apply Hub.W_refines _ _ hc
      · intro x
        exact (run_refines_at hF K w hw (h.options x).val).2 0
      · cases hx : h.exhaustive with
        | none => exact refines_refl _
        | some e => exact (run_refines_at hF K w hw e.val).2 0
    · intro idx
      rw [runAt, he, runAt, he]
      exact refines_refl _
  | tree t =>
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [runChoices, runAt, he] at hc
      cases hc
    · intro idx
      by_cases hi : idx < t.tree.size
      · let x : t.tree.Vertex := ⟨idx, hi⟩
        change refines ((F.runAt K w v).label x.val) ((F.runAt F.emptySet F.emptyWorld v).label x.val)
        rw [F.runAt_tree he, F.runAt_tree he]
        apply tree_refines
        intro p
        apply F.feed_refines
        intro s hs
        have hh := F.tree_source_hub hF he p s hs
        obtain ⟨c, hc⟩ := F.runChoices_nonempty (K := K) (w := w) hh
        obtain ⟨d, hd⟩ := F.runChoices_nonempty (K := F.emptySet) (w := F.emptyWorld) hh
        have ih := (run_refines_at hF K w hw s.val).1
        simp [readChoices, emptySet]
        refine ⟨?_, fun hz => by simp [hz] at hd, ?_⟩
        · split
          · simp
          · exact fun hz => by simp [hz] at hc
        · intro b hb
          by_cases hk : K s.val
          · simp [hk] at hb
            exact ih b (hb ▸ hw s.val hh hk)
          · exact ih b (by simpa [hk] using hb)
      · rw [runAt, he, runAt, he]
        simp only [runNode, hi, dite_false]
        exact refines_refl _
termination_by v.val
decreasing_by all_goals first | exact (h.options _).property | exact e.property | exact s.property

theorem run_refines_subset (hF : WellFormed F) {K₁ K₂ : F.HubSet}
    (hsub : ∀ v, K₁ v → K₂ v) (w : F.World)
    (hw : F.admissibleWorld K₂ w) (v : F.Vertex) :
    (∀ c ∈ F.runChoices K₂ w v, c ∈ F.runChoices K₁ w v) ∧
    (∀ idx, refines ((F.runAt K₂ w v).label idx) ((F.runAt K₁ w v).label idx)) := by
  classical
  cases he : F.node v with
  | hub h =>
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [F.runChoices_hub he, Hub.mem_choices] at hc ⊢
      apply Hub.W_refines _ _ hc
      · intro x
        exact (run_refines_subset hF hsub w hw (h.options x).val).2 0
      · cases hx : h.exhaustive with
        | none => exact refines_refl _
        | some e => exact (run_refines_subset hF hsub w hw e.val).2 0
    · intro idx
      rw [runAt, he, runAt, he]
      exact refines_refl _
  | tree t =>
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [runChoices, runAt, he] at hc
      cases hc
    · intro idx
      by_cases hi : idx < t.tree.size
      · let x : t.tree.Vertex := ⟨idx, hi⟩
        change refines ((F.runAt K₂ w v).label x.val) ((F.runAt K₁ w v).label x.val)
        rw [F.runAt_tree he, F.runAt_tree he]
        apply tree_refines
        intro p
        apply F.feed_refines
        intro s hs
        have hh := F.tree_source_hub hF he p s hs
        obtain ⟨c, hc⟩ := F.runChoices_nonempty (K := K₂) (w := w) hh
        obtain ⟨d, hd⟩ := F.runChoices_nonempty (K := K₁) (w := w) hh
        have ih := (run_refines_subset hF hsub w hw s.val).1
        simp only [readChoices]
        refine ⟨?_, ?_, ?_⟩
        · split
          · simp
          · exact fun hz => by simp [hz] at hc
        · split
          · simp
          · exact fun hz => by simp [hz] at hd
        · intro b hb
          by_cases hk₁ : K₁ s.val
          · have hk₂ := hsub s.val hk₁
            simpa [hk₁, hk₂] using hb
          · by_cases hk₂ : K₂ s.val
            · simp only [hk₂, ite_true, List.mem_singleton] at hb
              simpa [hk₁] using ih b (hb ▸ hw s.val hh hk₂)
            · simpa [hk₁, hk₂] using ih b (by simpa [hk₂] using hb)
      · rw [runAt, he, runAt, he]
        simp only [runNode, hi, dite_false]
        exact refines_refl _
termination_by v.val
decreasing_by all_goals first | exact (h.options _).property | exact e.property | exact s.property

end Framework

/-- Appendix A.4: a resolution gives an admissible run; admissible runs
refine the per-hub pass; and consistent assignments realizing the cuts
refine their run, even before legality is checked at the cuts. -/
theorem lemma_A4_soundness {n : Nat} {F : Framework n} (hF : WellFormed F)
    (K : F.HubSet) :
    (∀ σ : F.JointChoiceResolution, F.admissibleWorld K σ.choice ∧
      ∀ u : F.Argument, inGamma (F.resLabel σ u) (F.runLabel K σ.choice u)) ∧
    (∀ w, F.admissibleWorld K w →
      (∀ u : F.Argument, refines (F.runLabel K w u) (F.perHubLabel u)) ∧
      (∀ v c, c ∈ F.runChoices K w v → c ∈ F.runChoices F.emptySet F.emptyWorld v)) ∧
    (∀ (w : F.World) (a : F.Assignment), (∀ v, K v → a.choice v = w v) →
      (∀ v, ¬ K v → F.allows a v (a.choice v)) →
      (∀ u : F.Argument, inGamma (F.resolvedAt a u.vertex u.index.val) (F.runLabel K w u)) ∧
      (∀ v c, F.isHub v = true → F.allows a v c → c ∈ F.runChoices K w v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    have hs v := F.assignment_sound_at hF K σ.choice σ.toAssignment
      (fun _ _ => rfl) (fun v _ => σ.valid v) v
    exact ⟨fun v hv _ => ((hs v).1 _ (σ.valid v)).resolve_right (by simp [hv]),
      fun u => (hs u.vertex).2 u.index.val⟩
  · intro w hw
    exact ⟨fun u => (F.run_refines_at hF K w hw u.vertex).2 u.index.val,
      fun v => (F.run_refines_at hF K w hw v).1⟩
  · intro w a hf ha
    have hs := F.assignment_sound_at hF K w a hf ha
    exact ⟨fun u => (hs u.vertex).2 u.index.val,
      fun v c hv hc => ((hs v).1 c hc).resolve_right (by simp [hv])⟩

theorem theorem2_sound {n : Nat} {F : Framework n} (hF : WellFormed F)
    (K : F.HubSet) (σ : F.JointChoiceResolution) (u : F.Argument) :
    inGamma (F.resLabel σ u) (F.conditionedLabel K u) := by
  have ⟨hw, hu⟩ := (lemma_A4_soundness hF K).1 σ
  let p b := ∃ w : F.World, F.admissibleWorld K w ∧ inGamma b (F.runLabel K w u)
  have h : p (F.resLabel σ u) := ⟨σ.choice, hw, hu u⟩
  exact (inGamma_consensus (p := p) ⟨_, h⟩ _).mpr h

end Decaf

