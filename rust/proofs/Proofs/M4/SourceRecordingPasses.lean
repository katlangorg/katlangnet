import Proofs.M4.SourceScheduleBounds
import Proofs.M4.TerminalNotices

/-! The resolution and the two later calls that an eligible analysis keeps:
the identification of its declarations and the completion of its scopes. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection SourceAdmission.SourceBranches

/-- The calls behind an eligible analysis. -/
structure Passed (l : Loaded) (a x b : Analysis) (d : materialization.Deferred) : Prop where
  start : ∃ old, katlang_kernel.begin l = .ok (x,old,l.root)
  run : resolve x l.root = .ok b
  trace : Applied.Resolution x b
  stamped : materialization.Deferred.identify b.deferred b.program b.scopes
    (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok (d,a.program)
  covered : scope.Scopes.complete b.scopes a.program = .ok a.scopes
  facts : a.facts = b.facts
  map : a.map = b.map
  selection : a.selection = b.selection
  deferred : a.deferred = d

/-- An eligible analysis comes from a complete resolution. -/
theorem passed (actions : Expansion.ParserJobs.Actions) {l : Loaded} {a : Analysis}
    (input : Schedule.Input l) (pass : passes l = .ok a) (yes : Eligible a) :
    ∃ x b d, Passed l a x b d := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,read,root,load,image,_,entered⟩ := input
  obtain ⟨_,_,_,_,first,start,_⟩ := SourceScheduledEntry.opened single.single live fit legal read
    (by simp [root]) load image entered
  have empty := Applied.initial_selection first.choices
  rw [passes,start,bind_ok] at pass
  obtain ⟨b,solve,pass⟩ := returned pass
  obtain ⟨⟨d,g⟩,mark,pass⟩ := returned pass
  obtain ⟨o,_,pass⟩ := returned pass
  obtain ⟨⟨_,_⟩,_,pass⟩ := returned pass
  obtain ⟨⟨s,_⟩,index,pass⟩ := returned pass
  obtain ⟨_,judge,pass⟩ := returned pass
  obtain ⟨e,_,_,_,derive,rfl,_⟩ := Applied.classified judge
  obtain ⟨⟨_,_⟩,_,pass⟩ := returned pass
  obtain ⟨⟨_,_⟩,_,pass⟩ := returned pass
  obtain ⟨_,limit,pass⟩ := returned pass
  obtain ⟨_,call⟩ := RustM4.Configured.limit_result _
  cases Result.ok_injective (limit.symm.trans call)
  cases o with
  | some =>
    obtain ⟨_,_,pass⟩ := returned pass
    cases Result.ok_injective pass
    cases yes.2.2.2.1
  | none =>
    cases Result.ok_injective pass
    have full : e.complete = true := yes.2.2.2.2.2.2
    have clean := (Access.derived derive full).2.clean
    have trace := Applied.resolution solve empty yes.2.2.2.2.2.1 clean
    simp only [trace.clear,core.option.Option.is_none,Option.isNone_none,↓reduceIte] at mark index
    obtain ⟨_,same,mark⟩ := returned mark
    cases Result.ok_injective same
    obtain ⟨_,complete,index⟩ := returned index
    obtain ⟨_,_,index⟩ := returned index
    cases Result.ok_injective index
    exact ⟨_,b,d,⟨_,start⟩,solve,trace,mark,complete,rfl,rfl,rfl,rfl⟩

end RustM4.Configured.SourceRecording
