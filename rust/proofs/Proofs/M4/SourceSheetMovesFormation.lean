import Proofs.M4.SourceSheetMovesEvents

/-! No assumption about the emitted event sequence or the two prior
reports. In a completed ordinary series there are no forward faults,
even if the import tables themselves have changed. -/

namespace RustM4.Sheet.SourceSheetMoves.Emission

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Access.Root reports.formation

variable {o : Opening} {a : Settled o} {q : Edited o} {id : graph.Instance}
  {d v : reports.Reports} {g : graph.Graph} {sel : signature.Selection}
  {f : Formation} {job : completion.Event} {n : graph.Node}

set_option maxHeartbeats 1500000 in
private theorem loop (q : Edited o) (flags : Flags q.sel)
    (order : Pages.Schedule q.k q.u q.sel q.f) (empty : q.ed.issues.val = [])
    (first : scope.Index Usize) :
    ∀ d walk, Returns (Same d)
      (Reports.rewrite_loop1 q.overlay d q.z q.sel q.u q.ed.applications q.ed.complete
        q.ed.stopped q.ed.issues q.ed.omissions q.ed.ordinary q.ed.lifted q.ed.arranged q.ed.calls
        q.ed.bundles q.f first none walk) := by
  apply Reports.rewrite_loop1.fixpoint_induct q.overlay q.z q.sel q.u q.ed.applications
    q.ed.complete q.ed.stopped q.ed.issues q.ed.omissions q.ed.ordinary q.ed.lifted
    q.ed.arranged q.ed.calls q.ed.bundles q.f first
    (motive := fun rec_ => ∀ d walk, Returns (Same d) (rec_ d none walk))
  · frame_admissible
  intro rec_ ih d walk v run
  dsimp only at run
  obtain ⟨⟨event,_⟩,_,run⟩ := returned run
  cases event with
  | none => cases Result.ok_injective run; exact .refl _
  | some e =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact .refl _
    simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
    cases e <;> (
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact ih _ _ _ run
      obtain ⟨_,call,run⟩ := returned run
      exact (handle (first := first) flags order empty call).trans (ih _ _ _ run))

theorem report (q : Edited o) (flags : Flags q.sel)
    (order : Pages.Schedule q.k q.u q.sel q.f) (done : q.ed.complete = true)
    (run : Reports.rewrite d q.z q.sel q.u q.ed q.f q.overlay = .ok v) : Same d v := by
  obtain ⟨_,init,new,same⟩ := Pages.series order (rewrite_stored q done) q.applyStep done
  have none_ : q.ed.stopped = none ∧ q.ed.issues.val = [] := by
    rw [same]
    simp only [rewrite.Rewrites.empty,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
      bind_ok] at new
    cases Result.ok_injective new
    exact ⟨rfl,rfl⟩
  unfold Reports.rewrite at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have stop := none_.1
  simp only [stop,uncurry_apply_pair,bind_ok] at run
  obtain ⟨_,_,run⟩ := returned run
  exact loop q flags order none_.2 _ _ _ _ (by rw [stop]; exact run)

end RustM4.Sheet.SourceSheetMoves.Emission

namespace RustM4.Sheet.SourceSheetMoves

open SourceSheetResolution

def Checks : Prop :=
  ∀ {o : Opening} (q : Edited o), q.ed.complete = true → Answers q.toSettled →
    Configured.SourceFinalPlans.Lifted q.sel q.k q.u → Emission.Flags q.sel

theorem formation_of_flags (order : Schedules) (safe : Checks) : FormationReport := by
  intro o q done answers lift d v w _ _ run
  exact Emission.report q (safe q done answers lift) (order q done answers lift) done run

end RustM4.Sheet.SourceSheetMoves
