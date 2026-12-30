import Proofs.M4.IdleOrder
import Proofs.M4.IdleArrays
import Relations.M4.RoleInputs

/-! No scheduled scope means that the entire reference array
is unseen. The query about an output marker must nevertheless
inspect the unwrapped callee of every retained call. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel Roles

variable {g : graph.Graph} {refs : References} {n : graph.Node}

structure Vacant (g : graph.Graph) (refs : References) : Prop where
  order : Absent.GraceOrder g
  stored : Absent.Readable g
  places : ∀ i : graph.Node, i.val < g.nodes.val.length → written refs.map i = some i
  sites : refs.scopes.sites.val = List.replicate g.nodes.val.length none
  records : refs.facts.references.val = List.replicate g.nodes.val.length unseen

theorem Vacant.at_node (h : Vacant g refs) (live : n.val < g.nodes.val.length) :
    refs.facts.references.val[n.val]? = some unseen := by
  simp [h.records,live]

theorem plain_read {i e} (path : Plain g n i e) :
    g.nodes.val[i.val]? = some e := by
  induction path with
  | here read _ => exact read
  | grace _ _ _ ih => exact ih

def PlainPick (g : graph.Graph) (pick : Option graph.Node) : Prop :=
  ∀ i ∈ pick, i.val < g.nodes.val.length

theorem Vacant.reached (h : Vacant g refs) {e : graph.Expression}
    (hit : g.nodes.val[n.val]? = some e) :
    ∃ pick, reaches g refs.facts n pick e.term ∧ PlainPick g pick := by
  have noneAt : PlainPick g none := by simp [PlainPick]
  have ref := h.at_node (List.getElem?_eq_some_iff.mp hit).choose
  cases eq : e.term with
  | Call f row =>
    have inside := h.stored.callees _ (List.mem_of_getElem? hit) _ _ eq
    obtain ⟨i,u,path⟩ := h.order.plain f inside
    have low := (List.getElem?_eq_some_iff.mp (plain_read path)).choose
    refine ⟨_,⟨i,u,path,rfl⟩,?_⟩
    split
    · exact fun _ mem => by cases Option.some.inj mem; exact low
    exact noneAt
  | Dot => exact ⟨none,⟨unseen,ref,rfl⟩,noneAt⟩
  | _ => exact ⟨none,rfl,noneAt⟩

theorem Vacant.space (h : Vacant g refs) (live : n.val < g.nodes.val.length) :
    ∃ space decl, Space g refs.facts n space ∧
      carrier refs.scopes space decl ∧ outputMarker g decl none := by
  have ref := h.at_node live
  have hit := List.getElem?_eq_getElem live
  cases eq : g.nodes.val[n.val].term with
  | Dot _ _ _ list _ =>
    cases list
    · exact ⟨.Pending,none,⟨_,_,hit,ref,by rw [eq];rfl⟩,rfl,rfl⟩
    exact ⟨.Value,none,⟨_,_,hit,ref,by rw [eq];rfl⟩,rfl,rfl⟩
  | _ => exact ⟨.Pending,none,⟨_,_,hit,ref,by rw [eq];rfl⟩,rfl,rfl⟩

theorem Vacant.mark (h : Vacant g refs) (live : n.val < g.nodes.val.length) :
    Mark g refs n none := by
  have ref := h.at_node live
  have hit := List.getElem?_eq_getElem live
  have blank : member g refs n = none := by
    simp only [member,observation,h.places n live,hit,ref,Option.bind_eq_bind,Option.bind]
    cases g.nodes.val[n.val].term <;> rfl
  obtain ⟨i,e,path⟩ := h.order.plain n live
  obtain ⟨pick,found,inside⟩ := h.reached (plain_read path)
  rw [Mark,h.places n live]
  refine ⟨_,_,pick,hit,ref,?_,?_⟩
  · simp only [blank,Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false]
    exact ⟨i,e,path,found⟩
  cases pick with
  | none => rfl
  | some k => exact h.space (inside k rfl)

end RustM4.Configured.Idle
