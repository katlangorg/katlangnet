import Proofs.M4.AssignmentFinish
import Proofs.M4.ClauseHeader
import Proofs.M4.GroupFinish
import Proofs.M4.OpenMore
import Proofs.M4.ReservedHead

/-! A row can finish its scope, reschedule it, or start a new
declaration. Output rows reuse the actual offset read from the
enclosing body. All declaration callbacks are covered here. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

set_option maxHeartbeats 640000 in
theorem row {text scope} (ok : Safe w d p)
    (run : Parser.row p text scope = .ok q) : Safe w d q := by
  rw [Parser.row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨eof,_,run⟩ := returned run
  cases eof
  case true => exact ok.complete_groups run
  obtain ⟨closer,_,run⟩ := returned run
  cases closer
  case true =>
    obtain ⟨⟨_,root⟩,_,run⟩ := returned run
    cases root
    · exact ok.complete_groups run
    obtain ⟨_,err,run⟩ := returned run
    obtain ⟨_,skip,run⟩ := returned run
    exact (ok.input ((ok.tape.error err).skip skip)).plan run trivial
  obtain ⟨r,adjust,run⟩ := returned run
  have tape : SameTape w r := by
    split at adjust
    case isFalse => cases Result.ok_injective adjust;exact ok.tape
    obtain ⟨same,_,adjust⟩ := returned adjust
    cases same
    · cases Result.ok_injective adjust;exact ok.tape
    obtain ⟨starts,_,adjust⟩ := returned adjust
    cases starts
    case true => exact ok.tape.unseparated adjust
    obtain ⟨decl,_,adjust⟩ := returned adjust
    cases decl
    · cases Result.ok_injective adjust;exact ok.tape
    exact ok.tape.unseparated adjust
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨grace,_,run⟩ := returned run
  obtain ⟨⟨u,t,v,c,s,o⟩,move,run⟩ := returned run
  have mid : Safe w d ⟨u,t,v,c,s,o⟩ := by
    cases grace
    · cases Result.ok_injective move;exact ok.input tape
    obtain ⟨⟨_,_⟩,take,move⟩ := returned move
    obtain ⟨⟨_,_⟩,suf,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    obtain ⟨_,err,move⟩ := returned move
    cases Result.ok_injective move
    have old := (ok.input (tape.advance take).2).suffix suf
    exact old.input (old.tape.error err)
  obtain ⟨head,_,run⟩ := returned run
  obtain ⟨opening,_,run⟩ := returned run
  cases opening
  case true => exact mid.begin_open run
  obtain ⟨_,plan,run⟩ := returned run
  have state := mid.plan plan trivial
  cases head with
  | None =>
    obtain ⟨_,get,run⟩ := returned run
    exact state.push run (state.entries.scope get).2
  | Open | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,here,run⟩ := returned run
    obtain ⟨_,skip,run⟩ := returned run
    cases Result.ok_injective run
    exact state.input ((state.tape.here here).skip skip)
  | Property | PublicProperty | Clause | PublicClause => exact state.named run
  | Reserved => exact state.reserved_literal run
  | Binding => exact state.assignment run

theorem bodies {text x} (ok : Safe w d p)
    (valid : BodySlots x)
    (run : Parser.parse_body p text x = .ok q) : Safe w d q := by
  rw [Parser.parse_body.eq_def] at run
  cases x with
  | Scope => exact ok.row run
  | Property => exact ok.property run valid
  | Head => exact ok.finish_head run
  | Clause => exact ok.finish_clause run valid
  | Assignment => exact ok.finish_assignment run valid
  | Target => exact ok.open_target run valid
  | More => exact ok.more_targets run valid

end RustM4.ParserRoom.Safe
