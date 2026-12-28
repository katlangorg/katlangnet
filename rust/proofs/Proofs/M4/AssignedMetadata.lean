import Proofs.M4.AssignedAccess

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem metaCode (m : graph.Member)
    (room : k.symbols.val.length + (metadata (acc.val[m.val]?)).length ≤ Usize.max) :
    ∃ r, admission.written.metadata k acc m = .ok r ∧
      r.symbols.val = k.symbols.val ++ metadata (acc.val[m.val]?) ∧
      r.coefficients = k.coefficients := by
  rw [admission.written.metadata,fetch,bind_ok]
  cases kind : acc.val[m.val]? with
  | none =>
    rw [kind] at room
    obtain ⟨v,push,eq⟩ := RustM2.push k.symbols 0#usize (by simpa [metadata] using room)
    exact ⟨{k with symbols := v},by simp [push],eq,rfl⟩
  | some a =>
    rw [kind] at room
    cases a with
    | Exported =>
      obtain ⟨v,push,eq⟩ := RustM2.push k.symbols 0#usize (by simpa [metadata] using room)
      exact ⟨{k with symbols := v},by simp [push],eq,rfl⟩
    | Conditional =>
      obtain ⟨v,push,eq⟩ := RustM2.push k.symbols 1#usize (by simpa [metadata] using room)
      exact ⟨{k with symbols := v},by simp [push],eq,rfl⟩
    | Captured names owners =>
      have enough : k.symbols.val.length + 2 + names.val.length < Usize.max := by
        cases owners with
        | none => simp [metadata] at room;omega
        | some ds => simp [metadata] at room;split at room <;> simp at room <;> omega
      obtain ⟨a,flag,flagged⟩ := RustM2.push k.symbols 2#usize (by omega)
      obtain ⟨b,num,count⟩ := RustM2.push a (alloc.vec.Vec.len names) (by simp [flagged];omega)
      obtain ⟨c,run,eq⟩ := namesLoop (v := b) (rest_start (alloc.vec.Vec.deref names))
        (by simp [count,flagged];omega)
      have bound : c.val.length < Usize.max := by simp [eq,count,flagged];omega
      cases owners with
      | none =>
        obtain ⟨v,push,size⟩ := RustM2.push c 0#usize bound
        exact ⟨{k with symbols := v},by simp [flag,num,core.slice.Slice.iter,run,push],
          by simp [metadata,size,eq,count,flagged],rfl⟩
      | some ds =>
        by_cases none : ds.val = [] ∧ names.val = []
        · obtain ⟨v,push,size⟩ := RustM2.push c 0#usize bound
          have quiet : alloc.vec.Vec.is_empty ds = .ok true := by
            simp [alloc.vec.Vec.is_empty,none.1]
          have still : alloc.vec.Vec.is_empty names = .ok true := by
            simp [alloc.vec.Vec.is_empty,none.2]
          exact ⟨{k with symbols := v},
            by simp [flag,num,core.slice.Slice.iter,run,push,quiet,still],
            by simp [metadata,size,eq,count,flagged,none.1,none.2],rfl⟩
        simp [metadata,none] at room
        obtain ⟨v,yes,size⟩ := RustM2.push c 1#usize bound
        obtain ⟨w,write,width⟩ := RustM2.push v (alloc.vec.Vec.len ds)
          (by simp [size,eq,count,flagged];omega)
        obtain ⟨r,left,right,desc,nums⟩ := detailsLoop (k := {k with symbols := w})
          (rest_start (alloc.vec.Vec.deref ds)) (by simp [width,size,eq,count,flagged];omega)
        refine ⟨r,?_,by simp [metadata,none,desc,width,size,eq,count,flagged],nums⟩
        by_cases empty : ds.val = []
        · have quiet : alloc.vec.Vec.is_empty ds = .ok true := by
            simp [alloc.vec.Vec.is_empty,empty]
          have loud : alloc.vec.Vec.is_empty names = .ok false := by
            simpa [alloc.vec.Vec.is_empty] using fun h => none ⟨empty,h⟩
          simp [flag,num,core.slice.Slice.iter,run,yes,write,quiet,loud,left]
        have loud : alloc.vec.Vec.is_empty ds = .ok false := by
          simp [alloc.vec.Vec.is_empty,empty]
        simp [flag,num,core.slice.Slice.iter,run,yes,write,loud,right]

end RustM4.Written.Keys
