import Proofs.M4.SourceSheetMovesBegun

/-! No regions, one unit. Inspect the actual range allocation
and the actual state passed to unit, including its refusal vector. -/

namespace RustM4.Sheet.SourceSheetMoves.Tables

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.Idle (Range singleton recorded)
open signature (Selection)

variable {c d e : Selection} {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m u : budget.Meter} {o : Opening} {q : Picked o} {p : Survey q}

private theorem boundaries (s r) : ∀ it c,
    Tells Before c (signature.select.Selection.boundaries_loop0 it c s r) := by
  apply signature.select.Selection.boundaries_loop0.fixpoint_induct s r
    (motive := fun loop => ∀ it c, Tells Before c (loop it c))
  · frame_admissible
  intro loop ih it c
  dsimp only
  repeat' first | (refine moved ?_ (ih _ _); exact ⟨rfl,rfl,rfl⟩) | (apply finished; exact ⟨rfl,rfl,rfl⟩) | run_step

private theorem boundary {ks r}
    (call : signature.select.Selection.boundaries c s ks r = .ok d) : Before c d := by
  unfold signature.select.Selection.boundaries at call
  obtain ⟨_,_,call⟩ := returned call
  exact boundaries _ _ _ _ _ call

private theorem initial (t : Turn p) :
    t.start.ranges = singleton (none : Range) ∧ t.start.interrupted = none ∧
    t.start.refusals = alloc.vec.Vec.new _ := by
  obtain ⟨_,_,_,_,started⟩ := begun p
  have one := started.units.count
  rw [q.toSettled.order.2.1,List.length_nil] at one
  obtain ⟨set,eq⟩ := List.length_eq_one_iff.mp one
  obtain ⟨_,_,_,ranges,_,_,_,_,_,_,_,_,_,count,first,_⟩ := t.context
  rw [first]
  have empty : p.first.ranges = alloc.vec.Vec.new _ :=
    alloc.vec.Vec.ext _ _ started.ranges
  have rest : Rest ⟨alloc.vec.Vec.deref p.first.system.units,0⟩ [set] := by simp [Rest,eq]
  obtain ⟨_,get,stop⟩ := more rest
  rw [signature.select.Selection.select_loop0,get,empty] at count
  simp only [bind_ok,uncurry_apply_pair,Configured.Idle.one] at count
  rw [signature.select.Selection.select_loop0,exhausted stop,bind_ok] at count
  exact ⟨(Result.ok_injective count).symm,started.idle.2,alloc.vec.Vec.ext _ _ started.refusals⟩

theorem turn_fields (t : Turn p) :
    t.result.ranges = singleton (none : Range) ∧ t.result.interrupted = none ∧
      t.start.refusals = alloc.vec.Vec.new _ := by
  obtain ⟨zero,ok,nil⟩ := initial t
  obtain ⟨_,_,_,_,_,_,seen,_,entered,_,_,_,_,_,_,_,_,survey,cross,unit⟩ := t.context
  have a : Before t.start seen := survey_kept _ _ _ _ _ _ _ _ survey
  have b : Before seen entered := by
    split at cross
    · exact boundary cross
    cases Result.ok_injective cross
    exact ⟨rfl,rfl,rfl⟩
  have step : Cursor entered t.result := unit_kept _ _ _ _ _ _ _ unit
  exact ⟨step.ranges.trans (b.ranges.trans (a.ranges.trans zero)),
    step.interruption.trans (b.interruption.trans (a.interruption.trans ok)),nil⟩

def Refusals : Prop :=
  ∀ {o : Opening} (q : Picked o), Share o q.b 1 → Answers q.toSettled →
    ∀ p : Survey q, ∀ t : Turn p, t.result.refusals.val = []

theorem unit_tables (remaining : Refusals) : UnitTables := by
  intro o q room answers p t
  obtain ⟨pos,ok,nil⟩ := turn_fields t
  exact ⟨pos,ok,nil,(alloc.vec.Vec.ext _ _ (remaining q room answers p t) :
    t.result.refusals = alloc.vec.Vec.new _).trans nil.symm⟩

end RustM4.Sheet.SourceSheetMoves.Tables
