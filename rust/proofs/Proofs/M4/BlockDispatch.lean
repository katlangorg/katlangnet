import Proofs.M4.BlockRow
import Proofs.M4.BlockOpenList

/-! Property and clause callbacks release their row reservations
at exactly the point of publication. Other body actions retain the
address obligations in the tail. -/

namespace RustM4.ParserRoom.Blocks.Pass

open Aeneas.Std katlang_kernel RustM3 parser declarations

theorem bodies {p q : Parser} {text step} (prior : Start p (.Body step))
    (run : declarations.Parser.parse_body p text step = .ok q) : Active q := by
  rw [declarations.Parser.parse_body.eq_def] at run
  cases step with
  | Assignment => exact Tail.active (finish_assignment p _ _ _ run prior.tail)
  | Scope => exact Tail.active (row p _ _ _ run prior.tail)
  | Head => exact Tail.active (finish_head p _ _ _ run prior.tail)
  | Target => exact open_target prior.tail run
  | More => exact Tail.active (more_targets p _ _ prior _ run)
  | Property =>
    obtain ⟨xs,stack,ok,t,_⟩ := prior
    obtain ⟨after,same⟩ := property ok run
    exact Tail.active ⟨xs,same.symm ▸ stack,after,t⟩
  | Clause =>
    obtain ⟨xs,stack,ok,t,_⟩ := prior
    obtain ⟨after,same⟩ := finish_clause ok run
    exact Tail.active ⟨xs,same.symm ▸ stack,after,t⟩

end RustM4.ParserRoom.Blocks.Pass
