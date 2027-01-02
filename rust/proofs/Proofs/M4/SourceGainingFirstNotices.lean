import Proofs.M4.FirstNotices
import Proofs.M4.SourceGainingFirstUse
import Batteries.Tactic.Alias

/-! The prefix, count and overflow proofs use the same order and the
same detection state as the first-use proof.
These compatibility names add no independent proof claims. -/

namespace RustM4.Planned.FirstUse

alias count := _root_.RustM4.FirstUse.count
alias recorded := _root_.RustM4.FirstUse.recorded
alias reported := _root_.RustM4.FirstUse.reported

end RustM4.Planned.FirstUse
