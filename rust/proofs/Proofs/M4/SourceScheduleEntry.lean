import Proofs.M4.SourceScheduledEntry
import Proofs.M4.SourceScheduleSaves
import Proofs.M4.SourceParserApply

/-! Enter the production analyzer with the same parser evidence used
for module acquisition. The scope lookup and empty inferred index
refer to the actual return of begin, including its report-sink choice. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches

theorem initial_lookup (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Input l) :
    ∃ a old, katlang_kernel.begin l = .ok (a,old,l.root) ∧
      FirstLookup l a.scopes ∧ a.scopes.inferred.entries.val = [] := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,parse,root,run,image,edges,entered⟩ := input
  exact source_scheduled_entry single.single live t cap profile ops policy inputs fit legal
    d l i parse root run image edges entered

theorem opening (actions : Expansion.ParserJobs.Actions) : Opening := by
  intro l input
  obtain ⟨a,old,start,_⟩ := initial_lookup actions input
  exact ⟨a,old,start⟩

theorem progress (actions : Expansion.ParserJobs.Actions) (solve : Resolution)
    (check : Validation) (expose : Classification) (root : Checks) (storage : Tables)
    (examples : Supports) (resume : Resumptions) : Completion.SourceProgress :=
  progress_of_actions examples
    (stages (opening actions) solve check expose (publication_of_tables root storage))
    actions resume

end RustM4.Configured.Schedule
