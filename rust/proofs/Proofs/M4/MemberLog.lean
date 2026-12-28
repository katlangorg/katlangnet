import Proofs.M4.IdentityLog
import Proofs.M4.MemberTable

/-! A member insertion at one level cannot influence a duplicate at
another. Only the earliest repeated occurrence survives. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

structure Names (g : graph.Graph) (xs : List Part) (s : Order) : Prop where
  valid : Aligned s.members
  size : s.members.entries.val.length ≤ count g xs
  first : s.duplicate = xs.findSome? (sameLevel g)
  known : ∀ i n m, Entry s.members i n m → ∃ p ∈ xs, stored g p = some i

variable {g : graph.Graph} {d : Network} {xs : List Part} {p : Part}
    {s : Order} {i : graph.Instance}

theorem Names.skip (h : Names g xs s) (blank : stored g p = none) :
    Names g (xs ++ [p]) s := by
  have nil : group g p = [] := by simp [group,blank]
  have no : sameLevel g p = none := by simp [sameLevel,nil,Duplicate.candidate,Duplicate.second]
  refine ⟨h.valid,by simpa [count,nil] using h.size,?_,?_⟩
  · simpa [no] using h.first
  intro j title value read
  obtain ⟨q,mem,hit⟩ := h.known _ _ _ read
  exact ⟨q,List.mem_append_left _ mem,hit⟩

theorem Names.append (h : Names g xs s) (table : Table g d)
    (one : (xs ++ [p]).Nodup) (inside : xs ++ [p] ⊆ d.nodes)
    (id : stored g p = some i) {a ms} (body : g.bodies.val[i.val]? = some a)
    (props : List.Forall₂ (memberEdge g) a.properties.val ms) :
    ∃ keys, admission.order.Order.record_loop ⟨alloc.vec.Vec.deref a.properties,0⟩ s g i =
        .ok (Duplicate.record s keys (sameLevel g p)) ∧
      Names g (xs ++ [p]) (Duplicate.record s keys (sameLevel g p)) ∧
      HostRules.Declares g keys i ∧ ∀ j, j ≠ i → ∀ n m, Entry keys j n m ↔ Entry s.members j n m := by
  have groupEq : group g p = a.properties.val := by simp [group,id,body]
  have unused : Duplicate.Present s.members i [] := by
    intro n
    refine ⟨by simp,?_⟩
    rintro ⟨m,hit⟩
    obtain ⟨q,hq,eq⟩ := h.known _ _ _ hit
    have same := table.distinct p (inside (by simp)) q (inside (List.mem_append_left _ hq)) i id eq
    exact ((List.nodup_append.mp one).2.2 q hq p (by simp) same.symm).elim
  have bills := charge table one inside
  rw [groupEq] at bills
  have rest := rest_start (alloc.vec.Vec.deref a.properties)
  rw [deref_val] at rest
  obtain ⟨keys,run,good,len,old⟩ :=
    Duplicate.scan (reads props) rest h.valid unused (by have := h.size; omega)
  obtain ⟨r,run',decl,same⟩ := HostRules.table_row body (table.direct _ (List.mem_of_getElem? body))
    (HostRules.known_members props) h.valid
    (fun n m hit => nomatch (unused n).mpr ⟨m,hit⟩) (by have := h.size; omega) rest
  have eq : r.members = keys := by
    rw [Result.ok_injective (run'.symm.trans run)]
    rfl
  rw [eq] at decl same
  refine ⟨keys,by simpa [sameLevel,groupEq,Duplicate.candidate] using run,⟨good,?_,?_,?_⟩,decl,same⟩
  · simp only [Duplicate.record,count,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,groupEq,List.length_append]
    exact len.trans (Nat.add_le_add_right h.size _)
  · simp [Duplicate.record,h.first]
  intro j title value read
  by_cases eq : j = i
  · exact ⟨p,by simp,by rw [id,eq]⟩
  obtain ⟨q,hit,get⟩ := h.known _ _ _ ((old j eq title value).mp read)
  exact ⟨q,List.mem_append_left _ hit,get⟩

end RustM4.Admit.Walk
