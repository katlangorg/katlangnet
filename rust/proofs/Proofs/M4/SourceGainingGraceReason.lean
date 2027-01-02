import Proofs.M4.GraceReason
import Proofs.M4.SourceGainingGainAnswer
import Batteries.Tactic.Alias

/-! The Grace decision uses the confirmed answer. It cannot certify an
opened reason on evidence that exhausted its meter.
These compatibility names add no independent proof claims. -/

namespace RustM4.Planned.GraceReason

alias result := _root_.RustM4.GraceReason.result
alias opened := _root_.RustM4.GraceReason.opened
alias enclosing := _root_.RustM4.GraceReason.enclosing
alias fixed := _root_.RustM4.GraceReason.fixed
alias supply := _root_.RustM4.GraceReason.supply
alias decision := _root_.RustM4.GraceReason.decision

end RustM4.Planned.GraceReason
