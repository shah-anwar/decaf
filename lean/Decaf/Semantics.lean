import Decaf.Syntax

namespace Decaf

open Label

namespace Framework

variable {n : Nat} (F : Framework n)

abbrev World := (v : F.Vertex) → Choice (F.arity v)

/-- The orientation of each mutual child/parent edge and each undefined
annotation are independent local variables. The annotation indices are
the virtual-attacker port and the option of its source hub. -/
structure Assignment where
  choice : F.World
  orientation : F.Vertex → Nat → Bool
  undefinedValue : F.Vertex → Nat → Nat → Bool

def resolvedEmitter (v : F.Vertex) (c : Choice (F.arity v)) : Bool :=
  HubTemplate.eval .all c (F.emitterMap v)

def runEmitter (v : F.Vertex) (cs : List (Choice (F.arity v))) : Label :=
  HubTemplate.label .all cs (fun x => ofBool (F.emitterMap v x))

def resolveFeed {v : F.Vertex} (feed : Feed F.arity v)
    (choices : (s : Prior v) → Choice (F.arity s.val)) (undefinedValue : Nat → Bool) : Bool :=
  match feed with
  | .emitter s => !F.resolvedEmitter s.val (choices s)
  | .hubGate q s ss beta =>
    !(q.eval (choices s) (fun x =>
      match beta x with
      | .constant b => b
      | .undefined => undefinedValue x.val
      | .emitter j => F.resolvedEmitter (ss.get j).val (choices (ss.get j))))
  | .dependencyGate g => !(g.eval (fun s => F.resolvedEmitter s.val (choices s)))

def runFeed {v : F.Vertex} (feed : Feed F.arity v)
    (choices : (s : Prior v) → List (Choice (F.arity s.val))) : Label :=
  match feed with
  | .emitter s => (F.runEmitter s.val (choices s)).complement
  | .hubGate q s ss beta =>
    (q.label (choices s) (fun x =>
      match beta x with
      | .constant b => ofBool b
      | .undefined => .undec
      | .emitter j => F.runEmitter (ss.get j).val (choices (ss.get j)))).complement
  | .dependencyGate g => (g.label (fun s => F.runEmitter s.val (choices s))).complement

def resolvedInputs (a : F.Assignment) {v : F.Vertex} (t : TreeNode F.arity v) :
    t.tree.Input → Bool :=
  fun p => F.resolveFeed (t.feed p) (fun s => a.choice s.val) (a.undefinedValue v p.val)

/-- An original argument is a tree vertex whose role is not an internal
flattening helper. The helper still participates in the tree evaluation. -/
structure Argument where
  vertex : F.Vertex
  tree : TreeNode F.arity vertex
  inTree : F.node vertex = .tree tree
  index : tree.tree.Vertex
  original : tree.tree.argument index ≠ .gateRelianceHelper

noncomputable def resolvedAt (a : F.Assignment) (v : F.Vertex) (idx : Nat) : Bool :=
  match F.node v with
  | .hub _ => false
  | .tree t =>
    if h : idx < t.tree.size then
      t.tree.resolvedTree (fun x => a.orientation v x.val) (F.resolvedInputs a t) ⟨idx, h⟩
    else false

theorem resolvedAt_tree (a : F.Assignment) {v : F.Vertex} {t : TreeNode F.arity v}
    (h : F.node v = .tree t) (x : t.tree.Vertex) :
    F.resolvedAt a v x.val =
      t.tree.resolvedTree (fun y => a.orientation v y.val) (F.resolvedInputs a t) x := by
  simp [resolvedAt, h, x.isLt]

def allows (a : F.Assignment) (v : F.Vertex) (c : Choice (F.arity v)) : Prop :=
  match F.node v with
  | .tree _ => True
  | .hub h => Hub.All (fun x => F.resolvedAt a (h.options x).val 0)
      (h.exhaustive.elim true (fun e => F.resolvedAt a e.val 0)) c

/-- Definition 8. Legality of a hub choice is checked against the two-valued
labels of its upstream option trees and exhaustiveness argument. -/
structure JointChoiceResolution extends F.Assignment where
  valid : ∀ v, F.allows toAssignment v (choice v)

noncomputable def resLabel (σ : F.JointChoiceResolution) (u : F.Argument) : Bool :=
  F.resolvedAt σ.toAssignment u.vertex u.index.val

structure RunState (k : Nat) where
  choices : List (Choice k)
  label : Nat → Label

noncomputable def runNode {v : F.Vertex} (node : Node F.arity v)
    (upstream : (s : Prior v) → RunState (F.arity s.val))
    (cut : (s : Prior v) → List (Choice (F.arity s.val))) : RunState (F.arity v) :=
  match node with
  | .hub h =>
    ⟨Hub.choices (fun x => (upstream (h.options x)).label 0)
        (h.exhaustive.elim .in_ (fun e => (upstream e).label 0)),
      fun _ => .undec⟩
  | .tree t =>
    ⟨[], fun idx =>
      if h : idx < t.tree.size then
        t.tree.groundedTree (fun p => F.runFeed (t.feed p) cut) ⟨idx, h⟩
      else .undec⟩

/-- A fixed hub supplies a singleton to each of its downstream readers,
while its own choice list is computed from its incoming option trees. -/
noncomputable def runAt (K : F.HubSet) (w : F.World) (v : F.Vertex) : RunState (F.arity v) :=
  F.runNode (F.node v) (fun s => runAt K w s.val)
    (fun s => @ite _ (K s.val) (Classical.propDecidable _) [w s.val] (runAt K w s.val).choices)
termination_by v.val
decreasing_by all_goals exact s.property

noncomputable def runChoices (K : F.HubSet) (w : F.World) (v : F.Vertex) : List (Choice (F.arity v)) :=
  (F.runAt K w v).choices

noncomputable def runLabel (K : F.HubSet) (w : F.World) (u : F.Argument) : Label :=
  (F.runAt K w u.vertex).label u.index.val

def emptySet : F.HubSet := fun _ => False
def emptyWorld : F.World := fun _ => none

noncomputable def perHubLabel (u : F.Argument) : Label :=
  F.runLabel F.emptySet F.emptyWorld u

def admissibleWorld (K : F.HubSet) (w : F.World) : Prop :=
  ∀ v, F.isHub v = true → K v → w v ∈ F.runChoices K w v

/-- Definition 9. A unanimous IN or OUT among admissible runs gives the
conditioned label. For vertices outside the cone all runs give the
per-hub label, since no predecessor has a conditioned feed. -/
noncomputable def conditionedLabel (K : F.HubSet) (u : F.Argument) : Label :=
  consensus fun b => ∃ w : F.World, F.admissibleWorld K w ∧ inGamma b (F.runLabel K w u)

theorem runChoices_hub {K : F.HubSet} {w : F.World} {v : F.Vertex}
    {h : HubNode F.arity v} (hv : F.node v = .hub h) :
    F.runChoices K w v =
      Hub.choices (fun x => (F.runAt K w (h.options x).val).label 0)
        (h.exhaustive.elim .in_ (fun e => (F.runAt K w e.val).label 0)) := by
  rw [runChoices, runAt, hv]
  rfl

theorem runChoices_nonempty {K : F.HubSet} {w : F.World} {v : F.Vertex}
    (hv : F.isHub v = true) : ∃ c, c ∈ F.runChoices K w v := by
  cases heq : F.node v with
  | tree t => simp [isHub, heq, Node.isHub] at hv
  | hub h =>
    rw [F.runChoices_hub heq]
    obtain ⟨c, hc⟩ := Hub.W_nonempty
      (fun x => (F.runAt K w (h.options x).val).label 0)
      (h.exhaustive.elim .in_ (fun e => (F.runAt K w e.val).label 0))
    exact ⟨c, (Hub.mem_choices _ _ _).mpr hc⟩

noncomputable def readChoices (K : F.HubSet) (w : F.World) (v : F.Vertex) :
    List (Choice (F.arity v)) :=
  @ite _ (K v) (Classical.propDecidable _) [w v] (F.runChoices K w v)

theorem runAt_tree {K : F.HubSet} {w : F.World} {v : F.Vertex}
    {t : TreeNode F.arity v} (h : F.node v = .tree t) (x : t.tree.Vertex) :
    (F.runAt K w v).label x.val =
      t.tree.groundedTree (fun p => F.runFeed (t.feed p) (fun s => F.readChoices K w s.val)) x := by
  rw [runAt, h]
  simp only [runNode, readChoices, runChoices, dite_eq_left x.isLt]

end Framework

export Framework (World JointChoiceResolution resLabel runLabel perHubLabel admissibleWorld
  conditionedLabel)

end Decaf

