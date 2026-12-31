import Proofs.M4.SourceOwnedList
import Proofs.M4.SourceOwnedComparison
import Proofs.M4.SourceListStart
import Proofs.M4.SourceExpressionStart
import Proofs.M4.SourceOperatorActions
import Proofs.M4.SourceUnaryAction
import Proofs.M4.SourcePostfixStep
import Proofs.M4.SourcePrimaryAction
import Proofs.M4.SourceCloseAction
import Proofs.M4.SourceBracketAction
import Proofs.M4.SourceRetiredAction

/-! Every expression action preserves the document roots. In particular
the two continuations that extend an existing comparison or bundle
use the ownership proofs for the reached parser state. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open katlang_kernel parser

theorem expressions (e : expression.Step) : Preserves (.Expr e) := by
  cases e with
  | List => exact start_list _ _
  | More => exact source_more_action _ _
  | Expression => exact begin_action _
  | Operators => exact operators_action _
  | Binary => exact binary_action _ _
  | Compare => exact source_comparison_action _ _ _ _
  | Unary => exact unary_action
  | Negate => exact negate_action _
  | Power => exact power_action
  | Postfix => exact postfix_action
  | Primary => exact primary_action
  | Body => exact close_action _ _ _
  | Brackets => exact brackets_action _ _ _
  | Retired => exact retired_action _ _

theorem actions_of_bodies (bodies : ∀ b, Preserves (.Body b)) : Actions :=
  ⟨expressions,bodies,patterns⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
