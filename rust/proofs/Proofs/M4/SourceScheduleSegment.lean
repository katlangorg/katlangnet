import Proofs.M4.SourceScheduleBounds
import Proofs.M4.SourceScheduleStamp

/-! Recover the resolution run for the graph whose addresses matter
at publication. The solver receives the original program and empty
selection. Keep the actual output of the rewrite sequence. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM3.Projection SourceAdmission.SourceBranches

/-- Only the completed, rooted rewrite needs these bounds. -/
def Rewritten : Prop :=
  ∀ l, Input l → l.root ≠ none → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
    ∀ b, resolve a l.root = .ok b → Applied.Resolution a b →
      b.rewrites.complete = true → Arena b.program

private theorem initial_state (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Input l) : ∃ a old, katlang_kernel.begin l = .ok (a,old,l.root) ∧
      a.selection.finished = false := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,read,root,load,image,_,entered⟩ := input
  obtain ⟨_,_,_,_,start,eq,_⟩ := SourceScheduledEntry.opened single.single live fit legal read
    (by simp [root]) load image entered
  exact ⟨_,_,eq,Applied.initial_selection start.choices⟩

private theorem last_program {x a : Analysis} (last : check_limits x = .ok a) :
    a.program = x.program ∧ a.rewrites = x.rewrites ∧ a.exposure = x.exposure := by
  obtain ⟨_,call⟩ := limit_result x
  cases Result.ok_injective (last.symm.trans call)
  exact ⟨rfl,rfl,rfl⟩

theorem arenas (actions : Expansion.ParserJobs.Actions) (source : Rewritten) : Arenas := by
  intro l input a pass yes has
  have root : l.root ≠ none := (Applied.join pass yes).root ▸ has
  have done : a.rewrites.complete = true := yes.2.2.2.2.2.1
  obtain ⟨x,old,first,empty⟩ := initial_state actions input
  rw [passes,first,bind_ok] at pass
  obtain ⟨b,solve,pass⟩ := returned pass
  obtain ⟨⟨d,g⟩,mark,pass⟩ := returned pass
  obtain ⟨_,_,pass⟩ := returned pass
  obtain ⟨⟨_,_⟩,_,pass⟩ := returned pass
  obtain ⟨⟨_,_⟩,_,pass⟩ := returned pass
  obtain ⟨_,classifyStep,pass⟩ := returned pass
  obtain ⟨e,_,_,_,derive,rfl,_⟩ := Applied.classified classifyStep
  obtain ⟨⟨_,_⟩,_,pass⟩ := returned pass
  obtain ⟨⟨_,_⟩,_,pass⟩ := returned pass
  obtain ⟨_,limit,pass⟩ := returned pass
  have same := last_program limit
  have eq : a.program = g ∧ a.rewrites = b.rewrites ∧ a.exposure = e := by
    split at pass
    · cases Result.ok_injective pass
      exact same
    obtain ⟨_,_,pass⟩ := returned pass
    cases Result.ok_injective pass
    exact same
  rw [eq.2.1] at done
  have exposed : e.complete = true := by rw [← eq.2.2]; exact yes.2.2.2.2.2.2
  have clean := (Access.derived derive exposed).2.clean
  have settled := Applied.resolution solve empty done clean
  have ok := source l input root x old first b solve settled done
  simp only [settled.clear,core.option.Option.is_none,Option.isNone,ite_true] at mark
  obtain ⟨_,_,mark⟩ := returned mark
  rw [eq.1]
  exact ok.identified mark

end RustM4.Configured.Schedule
