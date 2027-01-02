import Proofs.M4.NoticeDetection
import Generated.KatlangKernel
import Batteries.Tactic.Alias

/-! The original step and loop names now use the generated diagnostic
sink, including both marker spellings and the closed pass.
These compatibility names add no independent proof claims. -/

namespace RustM4.Planned.Reporting.Pass

alias read := _root_.RustM4.Reporting.Pass.read
alias grace := _root_.RustM4.Reporting.Pass.grace
alias expression := _root_.RustM4.Reporting.Pass.expression
alias closedLoop := _root_.RustM4.Reporting.Pass.closedLoop
alias closed := _root_.RustM4.Reporting.Pass.closed
alias step := _root_.RustM4.Reporting.Pass.step
alias detectionLoop := _root_.RustM4.Reporting.Pass.detectionLoop
alias detection := _root_.RustM4.Reporting.Pass.detection

end RustM4.Planned.Reporting.Pass
