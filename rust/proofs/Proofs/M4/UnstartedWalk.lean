import Proofs.M4.Errors
import Proofs.M4.NativeInstall

/-! No module is inspected without a root. The extracted visitor still
allocates both bit vectors and reads the prelude's directive first. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM2 SourceImage

private theorem flags {α : Type} (loop : Iter α → Vec Bool → Result (Vec Bool))
    (stop : ∀ it acc, Rest it [] → loop it acc = .ok acc)
    (step : ∀ it acc x j b,
      core.slice.iter.IteratorSliceIter.next it = .ok (some x,j) →
      alloc.vec.Vec.push acc false = .ok b → loop it acc = loop j b)
    (v : Vec α) : ∃ w, loop ⟨alloc.vec.Vec.deref v,0⟩ (alloc.vec.Vec.new _) = .ok w := by
  have build {xs : List α} {it : Iter α} {acc : Vec Bool} (rest : Rest it xs)
      (room : acc.val.length + xs.length ≤ Usize.max) : ∃ w, loop it acc = .ok w := by
    induction xs generalizing it acc with
    | nil =>
      exact ⟨acc,stop it acc rest⟩
    | cons x xs ih =>
      obtain ⟨j,get,remaining⟩ := RustM2.more rest
      obtain ⟨b,put,len⟩ := RustM2.push acc false (by simp at room;omega)
      have cap : b.val.length + xs.length ≤ Usize.max := by
        simp [len] at room ⊢
        omega
      obtain ⟨w,run⟩ := ih remaining cap
      exact ⟨w,(step it acc x j b get put).trans run⟩
  exact build (rest_start _) (by simp)

variable {g : graph.Graph} {p : prelude.Prelude} {ops : Slice prelude.Operation}

theorem directive (cat : Catalogue g p ops) :
    ∃ a, graph.Graph.property g p.directive = .ok a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨⟨_,_,read⟩,_⟩,_⟩ := cat
  exact ⟨_,Admit.member read⟩

theorem absent (cat : Catalogue g p ops) (r : reports.Reports) :
    modules.unavailable g none p r = .ok (false,r) := by
  obtain ⟨_,entry⟩ := directive cat
  obtain ⟨_,bodies⟩ := flags modules.Walk.new_loop0
    (fun it acc tail => by rw [modules.Walk.new_loop0,exhausted tail];simp)
    (fun it acc x j b get push => by rw [modules.Walk.new_loop0,get];simp [push]) g.bodies
  obtain ⟨_,nodes⟩ := flags modules.Walk.new_loop1
    (fun it acc tail => by rw [modules.Walk.new_loop1,exhausted tail];simp)
    (fun it acc x j b get push => by rw [modules.Walk.new_loop1,get];simp [push]) g.nodes
  simp only [modules.unavailable,entry,modules.Walk.new,walk.Pending.new,core.slice.Slice.iter,
    bodies,nodes,bind_ok]
  rw [modules.unavailable_loop]
  simp [walk.Pending.pop]

end RustM4.Configured
