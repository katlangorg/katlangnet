import Proofs.M4.ParentGraph
import Proofs.M4.Weights

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural Ownership

variable {g : graph.Graph} {d : Network} {p : Part} {seen : List Part}

abbrev Marks := scope.Index Unit
abbrev Found := alloc.vec.Vec graph.Parent

structure Tracked (d : Network) (i : Marks) (seen : List Part) : Prop where
  valid : Aligned i
  size : i.entries.val.length = seen.length
  unique : seen.Nodup
  inside : seen ⊆ d.nodes
  reads : ∀ p, Entry i (address p).1 (address p).2 () ↔ p ∈ seen

variable {i : Marks}

theorem Tracked.bound (t : Tracked d i seen) : seen.length ≤ d.nodes.length :=
  t.unique.length_le_of_subset t.inside

theorem mark_space (cap : d.nodes.length + 2 ≤ Usize.max) (t : Tracked d i seen) (mem : p ∈ d.nodes) :
    (p ∈ seen ∧ admission.order.fresh i p = .ok (false,i)) ∨
    (p ∉ seen ∧ ∃ j, admission.order.fresh i p = .ok (true,j) ∧ Tracked d j (seen ++ [p])) := by
  have count := t.bound
  obtain ⟨b,j,put,ok,fresh,change⟩ :=
    insert t.valid (address p).1 (address p).2 () (by rw [t.size];omega)
  have update : admission.order.fresh i p = .ok (b,j) := by
    rw [admission.order.fresh,key,bind_ok]
    cases pair : address p
    rw [pair] at put
    exact put
  have yes : b = true ↔ p ∉ seen := by simpa [t.reads] using fresh
  cases b with
  | false =>
    have old : p ∈ seen := by simpa using yes
    have same : j = i := change
    exact .inl ⟨old,by simpa [same] using update⟩
  | true =>
    have new := yes.mp rfl
    simp only [↓reduceIte] at change
    refine .inr ⟨new,j,update,ok,by simp [change.1,t.size],?_,?_,?_⟩
    · simp [List.nodup_append,t.unique]
      exact fun _ h eq => new (eq ▸ h)
    · exact List.append_subset.mpr ⟨t.inside,by simpa using mem⟩
    intro r
    simp only [change.2,t.reads,List.mem_append,List.mem_singleton,and_true]
    exact or_congr Iff.rfl ⟨fun ⟨a,b⟩ => Structural.injective (Prod.ext a b),
      fun eq => by rw [eq];simp⟩

theorem mark (spec : Describes g d) (t : Tracked d i seen) (mem : p ∈ d.nodes) :
    (p ∈ seen ∧ admission.order.fresh i p = .ok (false,i)) ∨
    (p ∉ seen ∧ ∃ j, admission.order.fresh i p = .ok (true,j) ∧ Tracked d j (seen ++ [p])) :=
  mark_space spec.capacity t mem

theorem first_marks (d : Network) :
    ∃ i, scope.Index.new Unit = .ok i ∧ Tracked d i [] := by
  obtain ⟨i,make,ok,len,blank⟩ := empty Unit
  refine ⟨i,make,ok,by simp [len],by simp,by simp,?_⟩
  intro r
  exact ⟨fun h => (by cases (blank _ _ ()).mpr h),by simp⟩

end RustM4.ParentGraph
