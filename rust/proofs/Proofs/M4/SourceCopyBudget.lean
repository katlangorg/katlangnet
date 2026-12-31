import Proofs.M4.SourceCopyFloor
import Proofs.M4.SourceCopyDispatch

/-! A budget for the written part of the graph. The visit of a block
does not pay recursively for the activated body. That body has its
own share, taken only on the first insertion. Repeated positions in
an expression still pay for separate visits. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel materialization.copy

abbrev bodyTasks (i : graph.Instance) (opens output : List graph.Node) : List Step :=
  opens.map materialization.copy.Task.Visit ++ output.map materialization.copy.Task.Visit ++ [.Close i]

abbrev nodeTasks (n : graph.Node) (es : List Ownership.Address) : List Step :=
  (es.map fun a => materialization.copy.Task.Visit a.1).reverse ++ [.Leave n]

structure Budget (g : graph.Graph) (text : Slice materialization.Original) where
  domain : List graph.Instance
  expressions : List graph.Node
  cost : Step → Nat
  bodies : ∀ i ∈ domain, ∃ a o u v,
    g.bodies.val[i.val]? = some a ∧ text.val[i.val]? = some o ∧
    g.rows.val[o.opens.val]? = some u ∧ g.rows.val[o.output.val]? = some v ∧
    (∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p) ∧
    nested_bodies g a ⊆ domain ∧ u.val ++ v.val ⊆ expressions ∧
    work cost (bodyTasks i u.val v.val) + a.properties.val.length + a.arms.val.length ≤
      cost (.Body i) ∧
    row_slots o.opens + row_slots o.output + a.properties.val.length ≤ cost (.Close i)
  nodes : ∀ n ∈ expressions, ∃ e es, g.nodes.val[n.val]? = some e ∧
    Ownership.children g e.term = some es ∧ (∀ i, e.term = .Block i → i ∈ domain) ∧
    (∀ y ∈ es, y.1 ∈ expressions) ∧ work cost (nodeTasks n es) ≤ cost (.Visit n)

structure Room (g : graph.Graph) (due : Nat) : Prop where
  stack : due ≤ Usize.max
  nodes : g.nodes.val.length + due ≤ Usize.max
  bodies : g.bodies.val.length + due ≤ Usize.max
  rows : g.rows.val.length + due ≤ Usize.max
  links : g.links.val.length + due ≤ Usize.max
  members : g.members.val.length + due ≤ Usize.max

variable {g h t : graph.Graph} {text : Slice materialization.Original} {c d : Copies}
  {p q : Nat} {b : Budget g text}

theorem Room.reduce (before : Room g p) (le : q ≤ p) : Room g q := by
  obtain ⟨_,_,_,_,_,_⟩ := before
  constructor <;> omega

theorem Room.queue {xs js} (before : Room g p) (step : Enqueued g c h d xs js)
    (le : q + js.length ≤ p) : Room h q := by
  have rest := before.reduce (q := q) (by omega)
  constructor
  · exact rest.stack
  · rw [step.frame]; exact rest.nodes
  · rw [step.size]
    have := before.bodies
    omega
  · rw [step.frame]; exact rest.rows
  · rw [step.frame]; exact rest.links
  rw [step.frame]; exact rest.members

theorem Room.leave {e : graph.Expression} (before : Room g p) (le : q + 1 ≤ p)
    (step : TermGrowth g t) (shape : h = {t with nodes := h.nodes})
    (added : h.nodes.val = g.nodes.val ++ [e]) : Room h q := by
  have rest := before.reduce (q := q) (by omega)
  have more := step.count
  have rows := step.rows.length_le
  have links := step.links.length_le
  obtain ⟨_,_,_,_,_,_⟩ := before
  constructor
  · omega
  · rw [added,List.length_append,List.length_singleton]
    omega
  · rw [shape,step.shape]; exact rest.bodies
  · have size : h.rows = t.rows := by rw [shape]
    rw [size]
    omega
  · have size : h.links = t.links := by rw [shape]
    rw [size]
    omega
  rw [shape,step.shape]; exact rest.members

theorem Room.close {o j a y} (before : Room g p) (step : ClosedCopy g h o j a y)
    (le : q + row_slots o.opens + row_slots o.output + a.properties.val.length ≤ p) :
    Room h q := by
  have rest := before.reduce (q := q) (by omega)
  refine ⟨rest.stack,by rw [step.shape]; exact rest.nodes,by rw [step.bodies]; exact rest.bodies,
    ?_,by rw [step.shape]; exact rest.links,?_⟩
  · have := before.rows
    rw [step.rowCount]
    omega
  have := before.members
  rw [step.memberCount]
  omega

end RustM4.Clauses.CopyWalk
