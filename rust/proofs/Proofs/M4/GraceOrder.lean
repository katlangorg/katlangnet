import Proofs.M4.OperandReached
import Proofs.M4.AbsentIndex
import Relations.M4.RoleTarget

/-! A discarded Grace marker is still present in the expression
table when the source has no root. Every step towards its payload
strictly decreases the actual node index, including regrouped nodes. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel Lowering ParserRoom

variable {g h : graph.Graph} {d : raw.Document} {t : Slice U16}

def GraceOrder (g : graph.Graph) : Prop :=
  ∀ (i : Nat) (e : graph.Expression), g.nodes.val[i]? = some e →
    ∀ n : graph.Node, Roles.inner e.term = some n → n.val < i

private theorem inner {r : lower.Region} {names : graph.Names} {f term k}
    (image : Image r t d names f term) (edge : Roles.inner term = some k) :
    ∃ i side, f = .Grace i side ∧ Edge r.nodes i k := by
  cases image <;> simp only [Roles.inner] at edge <;> try contradiction
  cases Option.some.inj edge
  exact ⟨_,_,rfl,by assumption⟩

theorem Tables.order (tables : Tables g h t d) (base : ParserRoom.Base g)
    (operands : Operands.Safe d.tree) : GraceOrder h := by
  intro i e hit k link
  have within := (List.getElem?_eq_some_iff.mp hit).choose
  rw [tables.lengths.nodes,base.nodes,Nat.zero_add] at within
  have raw := List.getElem?_eq_getElem within
  obtain ⟨_,atId,image,_⟩ := tables.data.nodes _ _ raw
  simp only [baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,base.nodes,Nat.zero_add] at atId
  cases Option.some.inj (atId.symm.trans hit)
  obtain ⟨n,side,form,eq⟩ := inner image link
  simp only [Edge,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,base.nodes,Nat.zero_add] at eq
  rw [eq]
  exact operands.grace _ _ raw n side form

theorem GraceOrder.add (before : GraceOrder g) (stage : Additions g h) : GraceOrder h := by
  intro i e hit n link
  by_cases lt : i < g.nodes.val.length
  · have old := List.getElem?_eq_getElem lt
    cases Option.some.inj ((stage.preserved _ _ old).symm.trans hit)
    exact before _ _ old _ link
  rcases stage.terms e (List.mem_of_getElem? hit) with seen | newTerm
  · obtain ⟨j,old⟩ := List.mem_iff_getElem?.mp seen
    have low := (List.getElem?_eq_some_iff.mp old).choose
    exact (before _ _ old _ link).trans_le (low.le.trans (Nat.le_of_not_gt lt))
  generalize e.term = term at link newTerm
  cases newTerm <;> contradiction

theorem GraceOrder.plain (order : GraceOrder g) (n : graph.Node)
    (live : n.val < g.nodes.val.length) :
    ∃ i e, Roles.Plain g n i e := by
  have read := List.getElem?_eq_getElem live
  cases edge : Roles.inner g.nodes.val[n.val].term with
  | none => exact ⟨_,_,.here read edge⟩
  | some k =>
    have earlier := order _ _ read _ edge
    obtain ⟨_,_,tail⟩ := order.plain k (earlier.trans live)
    exact ⟨_,_,.grace read edge tail⟩
termination_by n.val
decreasing_by exact earlier

end RustM4.Configured.Absent
