import Proofs.M4.GainAnswer
import Proofs.M4.SourceGainingFixedGain
import Batteries.Tactic.Alias

/-! The solver separates the least closure from its reported answer.
The latter requires a clear evidence meter, including after the last root.
These compatibility names add no independent proof claims. -/

namespace RustM4.Planned.Propagation

alias expand := _root_.RustM4.Propagation.expand
alias settle := _root_.RustM4.Propagation.settle
alias ambiguity := _root_.RustM4.Propagation.ambiguity

end RustM4.Planned.Propagation
