import Proofs.M4.SourceSheetExposureCharges
import Proofs.M4.SourceSheetExposureCollect
import Proofs.M4.SourceSheetExposurePublication

/-! The two worksheet shapes have no deferred region. After collection
the solver is idle. Classifying members and computing row inputs take
no meter, regardless of the size of the tables they return. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {a : Analysis} {w : syntax.Worksheet} {m k : budget.Meter} {e : exposure.Exposure}

/-- The exact completion bit, together with a bound on the charges
and the branches of publication that are unreachable. -/
theorem derive (h : Ready a w) (clear : m.failure = none)
    (call : exposure.derive a.program a.scopes a.facts a.map (some 0#usize) true m = .ok (e,k)) :
    Pays m k (collecting w) (lookups w) ∧ (e.complete = true ↔ k.failure = none) ∧
    e.provisional.val = [] ∧ e.solved.val = [] ∧
    (e.complete = true → e.levels.links.val = Access.physical a.program a.scopes ∧
      e.members.val = List.replicate a.program.members.val.length (alloc.vec.Vec.new _) ∧
      ∃ f, exposure.rows.Flow.row_inputs f a.program (some 0#usize) = .ok e.rows) := by
  obtain ⟨f,make,clock,links,_,plan,fresh⟩ := Access.setup_slots h.layout m h.space
  have empty : alloc.vec.Vec.is_empty a.scopes.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,h.eager]
  simp only [exposure.derive,ite_true,clear,core.option.Option.is_some,Option.isSome,
    Bool.false_eq_true,ite_false,make,bind_ok] at call
  obtain ⟨g,walk,call⟩ := returned call
  obtain ⟨ok,paid⟩ := collect (.start links plan fresh) h.board walk
  rw [clock] at paid
  rw [ok.solve,bind_ok] at call
  obtain ⟨_,members,call⟩ := returned call
  obtain ⟨_,rows,call⟩ := returned call
  cases fail : g.clock.failure with
  | none =>
    simp only [fail,Bool.false_eq_true,ite_false,empty,bind_ok,ite_true] at call
    cases Result.ok_injective call
    exact ⟨paid,iff_of_true rfl fail,rfl,rfl,fun _ =>
      ⟨ok.levels,classified ok h.layout members,_,rows⟩⟩
  | some stop =>
    simp only [fail,ite_true,exposure.Exposure.withheld] at call
    obtain ⟨v,withheld,call⟩ := returned call
    obtain ⟨_,_,withheld⟩ := returned withheld
    cases Result.ok_injective withheld
    cases Result.ok_injective call
    exact ⟨paid,by simp [fail],rfl,rfl,by simp⟩

/-- Enough capacity for collection and an arbitrary reserve for a
subsequent pass. -/
theorem completes {i j} (h : Ready a w) (room : Room m (collecting w+i) (lookups w+j))
    (call : exposure.derive a.program a.scopes a.facts a.map (some 0#usize) true m = .ok (e,k)) :
    e.complete = true ∧ Room k i j := by
  obtain ⟨paid,done,_⟩ := derive h room.clear call
  have left := paid.reserve i j room
  exact ⟨done.mpr left.clear,left⟩

end RustM4.Sheet.SourceSheetExposure
