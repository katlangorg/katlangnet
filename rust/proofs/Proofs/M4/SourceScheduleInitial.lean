import Proofs.M4.SourceScheduleOpening
import Proofs.M4.SourceScheduledTables

/-! The first extension of the active structure tables is performed
on exactly the program, scopes and facts returned at entry. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches

theorem initial_tables (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    ∃ v, «structure».Facts.extend a.facts a.program a.scopes = .ok v := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨_,_,call,lookup,empty⟩ := initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,parse,root,run,image,edges,entered⟩ := input
  exact source_scheduled_tables single.single live t cap profile ops policy inputs fit legal
    d l i parse root run image edges entered _ _ start lookup empty

end RustM4.Configured.Schedule
