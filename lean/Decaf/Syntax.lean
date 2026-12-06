import Decaf.Tree

namespace Decaf

abbrev Prior {n : Nat} (v : Fin n) := {u : Fin n // u.val < v.val}
abbrev Choice (k : Nat) := Option (Fin k)

/-- A value annotation is a constant, an independent undefined value, or one
of the dependency hubs occurring in the value map of this gate. -/
inductive Annotation (m : Nat) where
  | constant (b : Bool)
  | undefined
  | emitter (source : Fin m)
  deriving DecidableEq, Repr

inductive Feed {n : Nat} (arity : Fin n → Nat) (v : Fin n) where
  | emitter (source : Prior v)
  | hubGate (template : HubTemplate) (source : Prior v)
      (sources : List (Prior v)) (beta : Fin (arity source.val) → Annotation sources.length)
  | dependencyGate (gate : DependencyGate (Prior v))

def Feed.sources {n : Nat} {arity : Fin n → Nat} {v : Fin n} :
    Feed arity v → List (Prior v)
  | .emitter source => [source]
  | .hubGate _ source values _ => source :: values
  | .dependencyGate gate => gate.inputs.map Prod.snd

structure TreeNode {n : Nat} (arity : Fin n → Nat) (v : Fin n) where
  tree : ReplyTree
  feed : tree.Input → Feed arity v

structure HubNode {n : Nat} (arity : Fin n → Nat) (v : Fin n) where
  options : Fin (arity v) → Prior v
  exhaustive : Option (Prior v)
  dependency : Bool
  positive : Fin (arity v) → Bool

inductive Node {n : Nat} (arity : Fin n → Nat) (v : Fin n) where
  | tree (tree : TreeNode arity v)
  | hub (hub : HubNode arity v)

namespace Node

variable {n : Nat} {arity : Fin n → Nat} {v : Fin n}

def isHub : Node arity v → Bool
  | .tree _ => false
  | .hub _ => true

def isDependencyHub : Node arity v → Bool
  | .tree _ => false
  | .hub h => h.dependency

def incoming : Node arity v → List (Prior v)
  | .tree t => (List.finRange t.tree.inputs).flatMap (fun p => (t.feed p).sources)
  | .hub h => (List.finRange (arity v)).map h.options ++ h.exhaustive.toList

end Node

/-- The macro-vertices are stored in topological order. Its wires are
generated from the concrete membership and feed occurrences. -/
structure Framework (n : Nat) where
  arity : Fin n → Nat
  node : (v : Fin n) → Node arity v
  depSide : Fin n → Bool

namespace Framework

variable {n : Nat} (F : Framework n)

abbrev Vertex (_ : Framework n) := Fin n
abbrev HubSet (F : Framework n) := F.Vertex → Prop

def isHub (v : F.Vertex) : Bool := (F.node v).isHub

def incoming (v : F.Vertex) : List (Prior v) := (F.node v).incoming

/-- Index a wire by its occurrence at the destination, keeping parallel
wires distinct even when their two endpoints coincide. -/
abbrev Edge (v : F.Vertex) := Fin (F.incoming v).length

def tail {v : F.Vertex} (e : F.Edge v) : F.Vertex := ((F.incoming v).get e).val

theorem tail_lt {v : F.Vertex} (e : F.Edge v) : (F.tail e).val < v.val :=
  ((F.incoming v).get e).property

structure Wire where
  head : F.Vertex
  index : F.Edge head
  deriving DecidableEq

def Wire.source (w : F.Wire) : F.Vertex := F.tail w.index

def wiresFrom (u : F.Vertex) : List F.Wire :=
  ((List.finRange n).flatMap fun v =>
    (List.finRange (F.incoming v).length).map (Wire.mk v)).filter (fun e => e.source == u)

@[simp] theorem mem_wiresFrom (e : F.Wire) (u : F.Vertex) :
    e ∈ F.wiresFrom u ↔ e.source = u := by
  have h : e ∈ (List.finRange n).flatMap (fun v =>
      (List.finRange (F.incoming v).length).map (Wire.mk v)) := by
    exact List.mem_flatMap.mpr ⟨e.head, List.mem_finRange _,
      List.mem_map.mpr ⟨e.index, List.mem_finRange _, by cases e; rfl⟩⟩
  simp [wiresFrom, h]

def outgoing (u : F.Vertex) : List F.Vertex := (F.wiresFrom u).map Wire.head

theorem mem_outgoing {u v : F.Vertex} :
    v ∈ F.outgoing u ↔ ∃ e : F.Edge v, F.tail e = u := by
  simp only [outgoing, List.mem_map, mem_wiresFrom]
  constructor
  · rintro ⟨⟨w, e⟩, h, rfl⟩
    exact ⟨e, h⟩
  · rintro ⟨e, h⟩
    exact ⟨⟨v, e⟩, h, rfl⟩

def emitterMap (v : F.Vertex) : Fin (F.arity v) → Bool :=
  match F.node v with
  | .tree _ => fun _ => false
  | .hub h => h.positive

def LocalWellFormed (v : F.Vertex) : Prop :=
  match F.node v with
  | .hub h =>
    0 < F.arity v ∧ (h.exhaustive = none ↔ F.arity v = 1) ∧
      F.depSide v = h.dependency ∧
      (∀ p ∈ (F.node v).incoming, F.depSide p.val = F.depSide v)
  | .tree t =>
    (∀ p, match t.feed p with
      | .emitter s =>
        (F.node s.val).isDependencyHub = true ∧ t.tree.inputKind p = .emitterHelper
      | .hubGate _ _ ss beta =>
        ss.Nodup ∧ (∀ s ∈ ss, (F.node s.val).isDependencyHub = true) ∧
        (∀ j : Fin ss.length, ∃ x, beta x = .emitter j) ∧
        t.tree.inputKind p = .virtualAttacker ∧
        t.tree.argument (t.tree.inputTarget p) = .gate
      | .dependencyGate g =>
        2 ≤ g.inputs.length ∧ (g.inputs.map Prod.snd).Nodup ∧
        (∀ s ∈ g.inputs.map Prod.snd, (F.node s.val).isDependencyHub = true ∧ F.arity s.val = 1 ∧
          ∀ x, F.emitterMap s.val x = true) ∧
        t.tree.inputKind p = .virtualAttacker ∧
        t.tree.argument (t.tree.inputTarget p) = .gate) ∧
    (∀ x, t.tree.argument x = .gate →
      (∃ p, t.tree.parent x = some p) ∧
      (∀ y p, t.tree.parent y = some p → p.vertex = x → p.isMutual = false) ∧
      ∃ p, t.tree.inputTarget p = x ∧ t.tree.inputKind p = .virtualAttacker ∧
        ∀ q, t.tree.inputTarget q = x → t.tree.inputKind q = .virtualAttacker → q = p) ∧
    (∀ x, t.tree.argument x = .gateRelianceHelper →
      (∃ p, t.tree.parent x = some p ∧ p.isMutual = false) ∧
      (∃ y p, t.tree.parent y = some p ∧ p.vertex = x ∧ p.isMutual = false ∧
        t.tree.argument y = .gate ∧
        ∀ z q, t.tree.parent z = some q → q.vertex = x → z = y) ∧
      ∀ p, t.tree.inputTarget p ≠ x) ∧
    t.tree.argument t.tree.root = .ordinary

end Framework

/-- The channel and border laws on the normalised forest. The parent and
predecessor indices encode the forest and acyclic-flow constraints. -/
structure WellFormed {n : Nat} (F : Framework n) : Prop where
  localRules : ∀ v, F.LocalWellFormed v
  crosses : ∀ v (e : F.Edge v), F.isHub (F.tail e) = !F.isHub v
  channel : ∀ t, F.isHub t = false → (F.outgoing t).length ≤ 1
  border : ∀ v (e : F.Edge v), F.depSide v = true → F.depSide (F.tail e) = true
  treeSide : ∀ t, F.isHub t = false →
    (F.depSide t = true ↔ ∃ h ∈ F.outgoing t, (F.node h).isDependencyHub = true)

/-- Appendix A.1, including the length bound on the list of actual edge
occurrences rather than the number of distinct successor vertices. -/
theorem lemma_A1_shape {n : Nat} {F : Framework n} (hF : WellFormed F) :
    (∀ u v, v ∈ F.outgoing u → F.isHub v = false → F.isHub u = true) ∧
    (∀ u v, v ∈ F.outgoing u → F.isHub v = true → F.isHub u = false) ∧
    (∀ t, F.isHub t = false → (F.outgoing t).length ≤ 1) := by
  refine ⟨?_, ?_, hF.channel⟩
  · intro u v hv ht
    obtain ⟨e, rfl⟩ := F.mem_outgoing.mp hv
    simpa [ht] using hF.crosses v e
  · intro u v hv ht
    obtain ⟨e, rfl⟩ := F.mem_outgoing.mp hv
    simpa [ht] using hF.crosses v e

end Decaf

