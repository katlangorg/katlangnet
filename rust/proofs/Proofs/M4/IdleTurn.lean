import Proofs.M4.IdleSystem

/-! The generated selector records one empty refusal interval.
The completed turn is visible and there is no interruption. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

variable {a : signature.Selection}

abbrev Range := Option (Usize × Usize × Usize)

def recorded := singleton (some (0#usize,0#usize,0#usize))

theorem refusal (no : a.interrupted = none) (ranges : a.ranges = recorded) :
    signature.Selection.refused a 0#usize = .ok false := by
  simp [signature.Selection.refused,signature.Selection.range,fetch,ranges,
    recorded,singleton,signature.Selection.impl.interrupted,no,core.option.Option.is_some]

theorem record_turn (empty : a.ranges = singleton (none : Range))
    (ok : a.interrupted = none) (nil : a.refusals = alloc.vec.Vec.new _) :
    signature.select.Selection.record_turn a 0#usize 0#usize 0#usize none =
      .ok (true,{a with ranges := recorded}) := by
  have whereAt := RustM3.update a.ranges 0#usize
  simp only [alloc.vec.Vec.deref_mut] at whereAt
  have len : alloc.vec.Vec.len a.refusals = 0#usize := by rw [nil];rfl
  have same : RustM3.write a.ranges 0#usize (some (0#usize,0#usize,0#usize)) = recorded := by
    apply alloc.vec.Vec.ext
    rw [RustM3.write_val,empty]
    rfl
  have hit : a.ranges.val[(0#usize).val]? = some none := by rw [empty];rfl
  simp only [signature.select.Selection.record_turn,lift,bind_ok,
    alloc.vec.Vec.deref_mut,uncurry_apply_pair,whereAt,hit,len]
  unfold RustM3.write at same
  rw [same,refusal (a := {a with ranges := recorded}) ok rfl]
  simp

theorem first_range :
    signature.select.Selection.select_loop0
      ⟨alloc.vec.Vec.deref (singleton (alloc.vec.Vec.new signature.Key)),0⟩
      (alloc.vec.Vec.new Range) = .ok (singleton (none : Range)) := by
  have first : Rest ⟨alloc.vec.Vec.deref (singleton (alloc.vec.Vec.new signature.Key)),0⟩
      [alloc.vec.Vec.new signature.Key] := by simp [Rest,singleton]
  obtain ⟨_,get,stop⟩ := RustM2.more first
  rw [signature.select.Selection.select_loop0,get]
  simp only [bind_ok,uncurry_apply_pair,one]
  rw [signature.select.Selection.select_loop0,exhausted stop]
  simp

end RustM4.Configured.Idle
