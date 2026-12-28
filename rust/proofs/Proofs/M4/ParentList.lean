import Relations.M4.Identified
import Proofs.M4.ParentTrace
import Proofs.M4.Incoming

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural

variable {d : Network} {g : graph.Graph} {root : Part} {ps : List graph.Parent}

theorem Order.mem (h : Order d root ps) (k : graph.Parent) : k ∈ ps ↔ Reached d root (.Level k) := by
  obtain ⟨out,visit,rfl⟩ := h
  rw [←visit.exact,List.mem_filterMap]
  constructor
  · rintro ⟨p,inside,eq⟩
    cases p <;> simp [parent] at eq
    rwa [←eq]
  exact fun hit => ⟨_,hit,rfl⟩

theorem parents (spec : Describes g d) (mem : root ∈ d.nodes) :
    ∃ r, admission.order.parents g root = .ok r ∧ Order d root r.val := by
  have cap := spec.capacity
  obtain ⟨i,new,initial⟩ := first_marks d
  obtain ⟨s,start,empty⟩ := Stack.fresh Task
  obtain ⟨w,add,stack⟩ := Stack.push empty (.Enter root) (by simp;omega)
  obtain ⟨r,out,run,visit,_,record⟩ := trace (v := alloc.vec.Vec.new _) spec initial
    rfl stack (.enter mem .nil (by simp))
  have order : Order d root r.val := ⟨out,visit,record⟩
  by_cases none : g.levels.val = []
  · have no : r.val = [] := by
      by_contra nonempty
      obtain ⟨k,hit⟩ := List.exists_mem_of_ne_nil _ nonempty
      have bound := ((order.mem k).mp hit).bounded spec mem
      simp [none] at bound
    rw [no] at order
    exact ⟨alloc.vec.Vec.new _,by simp [admission.order.parents,
      alloc.vec.Vec.is_empty,alloc.vec.Vec.length,none],order⟩
  exact ⟨r,by simpa [admission.order.parents,alloc.vec.Vec.is_empty,
    alloc.vec.Vec.length,none,new,start,add,walkFrom] using run,order⟩

theorem parent_check (spec : Describes g d) (mem : root ∈ d.nodes) :
    ∃ r b, admission.order.parents g root = .ok r ∧ Order d root r.val ∧
      admission.provenance.incoming g (alloc.vec.Vec.deref r) = .ok b ∧
      (b = true ↔ Misplaced g d root) := by
  obtain ⟨r,run,order⟩ := parents spec mem
  have bounded : ∀ k ∈ r.val, k.val < g.levels.val.length :=
    fun k hit => ((order.mem k).mp hit).bounded spec mem
  obtain ⟨b,read,law⟩ := Host.incoming (g := g)
    (alloc.vec.Vec.deref r) (by simpa using bounded)
  exact ⟨r,b,run,order,read,by simpa [Misplaced,order.mem] using law⟩

end RustM4.ParentGraph
