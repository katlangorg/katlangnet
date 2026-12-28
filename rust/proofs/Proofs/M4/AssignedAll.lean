import Proofs.M4.AssignedPrefix
import Proofs.M4.DeclarationsRun

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

open ParentGraph Admit.Walk
variable {d : Network} {xs : List Part} {root : Part} {order : admission.order.Order}

theorem reachableNodes (table : Table g d) (here : root ∈ d.nodes)
    (tour : Tour d [] [root] xs) : xs ⊆ d.nodes := by
  intro p hp
  have reaches := (tour.exact p).mp hp
  clear hp
  induction reaches with
  | here => exact here
  | next _ step ih =>
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp step
    exact table.closed _ ih e he

theorem fill (table : Table g d) (bounds : Room g acc) (here : root ∈ d.nodes)
    (sequence : Sequence g d root order) (tour : Tour d [] [root] xs) :
    ∃ start t, admission.declarations.Tracker.new = .ok start ∧
      admission.declarations.Tracker.add_loop0
        ⟨alloc.vec.Vec.deref order.after,0⟩ start g acc = .ok t ∧
      Sound g acc t.exact ∧ ∀ p ∈ xs, AvailablePart g t.exact p := by
  have same := sequence.same _ tour
  have valid := reachableNodes table here tour
  have inside : order.after.val ⊆ d.nodes := fun {_} hx => valid (same.mem_iff.mpr hx)
  obtain ⟨one,_⟩ := Admit.Walk.unique sequence tour
  have len := one.length_le_of_subset valid
  have cap := table.space.parts
  obtain ⟨start,new,ok,space⟩ := freshTracker g acc
  have rest : Rest ⟨alloc.vec.Vec.deref order.after,0⟩ (order.after.val ++ []) := by
    rw [List.append_nil]
    simpa only [deref_val] using rest_start (alloc.vec.Vec.deref order.after)
  have amount := same.length_eq
  obtain ⟨j,t,last,run,sound,_,all⟩ := fillPrefix table bounds sequence.post inside rest start ok
    (smaller space (m := 2 * order.after.val.length + 0) (by omega))
  refine ⟨start,t,new,?_,sound,fun p hp => all p (same.mem_iff.mp hp)⟩
  rw [run,admission.declarations.Tracker.add_loop0,exhausted last,bind_ok]
  rfl

end RustM4.Written.Keys
