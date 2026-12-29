import Proofs.M4.OpenNormalization
import Proofs.M4.ExpressionPrimary

/-! Explicit open targets use the expression parser. A quoted module
target writes a string node and a call over a fresh argument list. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations.opens

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

private theorem last_receiver (p) : ∀ i, Kept w d p (Parser.check_target_loop p i) := by
  apply Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Kept w d p (loop i))
  · frame_admissible
  intro loop ih i out run ok
  dsimp only at run
  obtain ⟨e,_,run⟩ := returned run
  cases k : e.form <;> rw [k] at run
  case' Dot n _ args _ =>
    cases args
    · exact ih n out run ok
  all_goals cases Result.ok_injective run;exact ok

theorem check_target {text n} (ok : Safe w d p)
    (run : Parser.check_target p text n = .ok q) : Safe w d q := by
  rw [Parser.check_target] at run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,walk,run⟩ := returned run
  have mid := last_receiver _ _ _ walk ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,capture⟩,_,run⟩ := returned run
  cases capture
  case true => exact mid.open_error run
  obtain ⟨plain,_,run⟩ := returned run
  cases plain
  case true => cases Result.ok_injective run;exact mid
  obtain ⟨load,_,run⟩ := returned run
  cases load
  · exact mid.open_error run
  cases Result.ok_injective run;exact mid

theorem open_target {xs : OpenList} (ok : Safe w d p)
    (run : Parser.open_target p xs = .ok q)
    (valid : xs.items.val < Usize.max) : Safe w d q := by
  rw [Parser.open_target] at run
  obtain ⟨_,plan,run⟩ := returned run
  have mid := ok.plan plan valid
  obtain ⟨quoted,check,run⟩ := returned run
  cases quoted
  · exact mid.push run trivial
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨tok,tape⟩ := mid.tape.advance take
  obtain ⟨_,form,run⟩ := returned run
  obtain ⟨⟨_,_⟩,url,run⟩ := returned run
  have first := mid.entries.emit url (text_payload tok (advance_kind check take) form)
  obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
  obtain ⟨_,put,run⟩ := returned run
  obtain ⟨⟨_,_⟩,emit,run⟩ := returned run
  obtain ⟨next,small⟩ := first.bundle alloc
  have last := (next.put put).emit emit trivial
  exact ((mid.input tape).arena last).emit run small

theorem begin_open {scope} (ok : Safe w d p)
    (run : Parser.begin_open p scope = .ok q) : Safe w d q := by
  rw [Parser.begin_open] at run
  obtain ⟨s,duplicate,run⟩ := returned run
  have once : Safe w d s := by
    split at duplicate
    · obtain ⟨_,here,duplicate⟩ := returned duplicate
      cases Result.ok_injective duplicate
      exact ok.input (ok.tape.here here)
    cases Result.ok_injective duplicate;exact ok
  obtain ⟨late,_,run⟩ := returned run
  obtain ⟨u,adjust,run⟩ := returned run
  have state : Safe w d u := by
    cases late
    · cases Result.ok_injective adjust;exact once
    obtain ⟨_,here,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact once.input (once.tape.here here)
  obtain ⟨_,plan,run⟩ := returned run
  have mid := state.plan plan trivial
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  have tape := (mid.tape.advance take).2
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' true =>
    obtain ⟨target,_,run⟩ := returned run
    cases target
    case true =>
      obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
      obtain ⟨entries,small⟩ := mid.entries.bundle alloc
      exact ((mid.input tape).arena entries).plan run small
  all_goals
    obtain ⟨⟨o,_⟩,stand,run⟩ := returned run
    obtain ⟨r,adjust,run⟩ := returned run
    have kept : SameTape w r := by
      have before := (tape.stand_in stand).1
      cases o
      · exact before.error adjust
      cases Result.ok_injective adjust;exact before
    obtain ⟨group,_,run⟩ := returned run
    cases group
    · cases Result.ok_injective run;exact mid.input kept
    obtain ⟨_,err,run⟩ := returned run
    cases Result.ok_injective run
    exact mid.input (kept.error err)

end RustM4.ParserRoom.Safe
