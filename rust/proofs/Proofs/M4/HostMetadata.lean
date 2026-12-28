import Relations.M4.Registration
import Proofs.M4.Iteration

namespace RustM4.Host.Registration

open Aeneas.Std katlang_kernel RustM2

private theorem copy {α : Type}
    (f : core.slice.iter.Iter α → Vec α → Result (Vec α))
    (endAt : ∀ {it} (v : Vec α), Rest it [] → f it v = .ok v)
    (step : ∀ {it it' x v u},
      core.slice.iter.IteratorSliceIter.next it = .ok (some x,it') →
      alloc.vec.Vec.push v x = .ok u → f it v = f it' u)
    {it xs} (tail : Rest it xs) (v : Vec α)
    (room : v.val.length + xs.length ≤ Usize.max) :
    ∃ w, f it v = .ok w ∧ w.val = v.val ++ xs := by
  induction xs generalizing it v with
  | nil => exact ⟨_,endAt v tail,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    simp only [List.length_cons] at room
    obtain ⟨u,put,append⟩ := RustM2.push v x (by omega)
    rw [step get put]
    have size : u.val.length = v.val.length + 1 := by simp [append]
    obtain ⟨w,run,same⟩ := ih rest u (by omega)
    exact ⟨w,run,by simp [same,append]⟩

theorem names (ns : Vec graph.Name) :
    host.metadata_loop0 ⟨alloc.vec.Vec.deref ns,0⟩ (alloc.vec.Vec.new _) = .ok ns := by
  obtain ⟨w,run,eq⟩ := copy host.metadata_loop0
    (by intro it v h;rw [host.metadata_loop0,exhausted h,bind_ok];rfl)
    (by intro it it' x v u get put;rw [host.metadata_loop0,get,bind_ok];simp [put])
    (rest_start (alloc.vec.Vec.deref ns)) (alloc.vec.Vec.new _) (by simp)
  have same : w = ns := by apply alloc.vec.Vec.ext;simpa using eq
  rwa [same] at run

theorem owners (os : Vec host.Requirement) :
    host.metadata_loop1 ⟨alloc.vec.Vec.deref os,0⟩ (alloc.vec.Vec.new _) = .ok os := by
  obtain ⟨w,run,eq⟩ := copy host.metadata_loop1
    (by intro it v h;rw [host.metadata_loop1,exhausted h,bind_ok];rfl)
    (by intro it it' x v u get put;rw [host.metadata_loop1,get,bind_ok];simp [put])
    (rest_start (alloc.vec.Vec.deref os)) (alloc.vec.Vec.new _) (by simp)
  have same : w = os := by apply alloc.vec.Vec.ext;simpa using eq
  rwa [same] at run

theorem access (x : host.Access) : host.metadata x = .ok x := by
  cases x with
  | Captured ns os => cases os <;> simp [host.metadata,core.slice.Slice.iter,names,owners]
  | _ => rfl

theorem site (s : Option source.Span) : host.site s = .ok (s.map fun s => ⟨0#usize,s⟩) := by
  cases s <;> rfl

end RustM4.Host.Registration
