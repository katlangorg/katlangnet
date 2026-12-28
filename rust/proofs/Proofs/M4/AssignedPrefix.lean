import Proofs.M4.AssignedVisit
import Proofs.M4.Conflict
import Proofs.M4.ParentGraph

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

open ParentGraph Admit.Walk
variable {d : Network} {xs : List Part}

theorem freshTracker (g : graph.Graph) (a : Slice host.Access) :
    ∃ start, admission.declarations.Tracker.new = .ok start ∧
      Sound g a start.exact ∧ Limit start.exact Usize.max := by
  obtain ⟨index,get,_⟩ := Ownership.empty graph.Instance
  obtain ⟨shapes,make,catalog,bound,absent⟩ := Written.fresh
  refine ⟨⟨shapes,index⟩,by simp [admission.declarations.Tracker.new,make,get],
    ⟨catalog,?_⟩,bound⟩
  intro tag i x hx
  exact False.elim (absent tag i ⟨x,hx⟩)

/-- The dependency order is the one saved by the admission traversal.
The continuation includes every component not yet processed. -/
theorem fillPrefix (table : Table g d) (bounds : Room g acc)
    (order : Finishes d xs) (valid : xs ⊆ d.nodes)
    {it} {endings : List Part} (tail : Rest it (xs ++ endings))
    (start : admission.declarations.Tracker) (ok : Sound g acc start.exact)
    (room : Limit start.exact (2 * xs.length + n)) :
    ∃ j t, Rest j endings ∧
      admission.declarations.Tracker.add_loop0 it start g acc =
        admission.declarations.Tracker.add_loop0 j t g acc ∧
      Sound g acc t.exact ∧ Limit t.exact n ∧
      ∀ p ∈ xs, AvailablePart g t.exact p := by
  induction order generalizing it endings n with
  | start => exact ⟨it,start,tail,rfl,ok,by simpa using room,by simp⟩
  | @next xs p _ earlier ih =>
    rw [List.append_assoc] at tail
    have room' : Limit start.exact (2 * xs.length + (2+n)) := by
      apply smaller room
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    obtain ⟨i,t,left,equation,sound,space,covered⟩ :=
      ih (fun {_} hx => valid (List.mem_append_left _ hx)) tail room'
    have ready : Scheduled g t.exact (d.children p) := fun e he => covered _ (earlier e he)
    have here : p ∈ d.nodes := valid (by simp)
    obtain ⟨u,put,all,limit,keep,added⟩ := visitPart table here sound bounds space ready
    obtain ⟨j,get,rest⟩ := RustM2.more left
    refine ⟨j,{t with exact := u},rest,?_,all,limit,?_⟩
    · rw [equation,admission.declarations.Tracker.add_loop0,get,bind_ok]
      simp [put]
    intro q hq
    rcases List.mem_append.mp hq with mem|last
    · exact keep.part (covered q mem)
    cases List.mem_singleton.mp last
    exact added

end RustM4.Written.Keys
