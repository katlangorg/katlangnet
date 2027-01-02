import Proofs.M4.SourceExpressionActions
import Proofs.M4.SourceFamilyPublication
import Proofs.M4.SourceFrontierClause
import Proofs.M4.SourceOpenTarget
import Proofs.M4.SourceOwnedHead
import Proofs.M4.SourceOwnedOpen
import Proofs.M4.SourceOwnedScope
import Proofs.M4.SourceOwnedWriters
import Proofs.M4.SourceScheduleOpening

/-! Every action of the parser keeps the document roots, so the parser
obligation is closed. A document of a parser that was still running at the
end counts each declaration once, with or without reported errors, and a
clean one reaches every body that declares a name. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

theorem source_parser_actions : Actions := actions_of_bodies fun b => by
  cases b with
  | Scope s => exact source_scope_action s
  | Property i n p m r => exact source_property_action i n p m r
  | Assignment a => exact source_assignment_action a
  | More o => exact source_open_more o
  | Head h => exact source_head_action h
  | Clause c => exact clause c
  | Target o => exact open_target o

/-- The loader receives these facts about its documents without a premise. -/
theorem source_documents : Documents ∧ BlockedDocuments ∧ LiveDeclarations :=
  source_parser_actions.documents

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

namespace RustM4.Configured.Schedule

/-- The first production stage. Every loaded input starts the analysis with
the lookup tables of its own program. -/
theorem source_opening : Opening :=
  opening SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions

end RustM4.Configured.Schedule
