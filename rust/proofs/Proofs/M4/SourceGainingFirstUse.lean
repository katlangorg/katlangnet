import Proofs.M4.FirstUse
import Proofs.M4.SourceGainingFixedGain
import Batteries.Tactic.Alias

/-! The original order and gate names now denote the first-use proof on
the generated detection state. This includes the gate and order constructors.
These compatibility names add no independent proof claims. -/

namespace RustM4.Planned.FirstUse

alias Gate := _root_.RustM4.FirstUse.Gate
alias Gate.inactive := _root_.RustM4.FirstUse.Gate.inactive
alias Gate.provisional := _root_.RustM4.FirstUse.Gate.provisional
alias Gate.lookup := _root_.RustM4.FirstUse.Gate.lookup
alias Order := _root_.RustM4.FirstUse.Order
alias Order.done := _root_.RustM4.FirstUse.Order.done
alias Order.skip := _root_.RustM4.FirstUse.Order.skip
alias Order.repeated := _root_.RustM4.FirstUse.Order.repeated
alias Order.wait := _root_.RustM4.FirstUse.Order.wait
alias Order.first := _root_.RustM4.FirstUse.Order.first
alias replay := _root_.RustM4.FirstUse.replay
alias bare := _root_.RustM4.FirstUse.bare
alias pending := _root_.RustM4.FirstUse.pending
alias certain := _root_.RustM4.FirstUse.certain
alias unique := _root_.RustM4.FirstUse.unique
alias loop := _root_.RustM4.FirstUse.loop
alias closed_order := _root_.RustM4.FirstUse.closed_order
alias history := _root_.RustM4.FirstUse.history

end RustM4.Planned.FirstUse
