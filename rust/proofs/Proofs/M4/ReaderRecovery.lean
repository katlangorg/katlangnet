import Proofs.M4.ReaderTokens

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 reader

variable {w : Driver.SourceFile} {r q : Reader}

theorem SameTape.enter {k b} (tape : SameTape w r)
    (call : Reader.enter r k = .ok (b,q)) : SameTape w q := by
  rw [Reader.enter] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,report,call⟩ := returned call
    cases Result.ok_injective call
    have same := tape.here report
    exact same
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact tape

theorem SameTape.exit {k} (tape : SameTape w r)
    (call : Reader.exit r k = .ok q) : SameTape w q := by
  rw [(Recovery.exit _ _).1] at call
  cases Result.ok_injective call
  exact tape

theorem SameTape.begin {stop k b} (tape : SameTape w r)
    (call : Reader.begin r stop k = .ok (b,q)) : SameTape w q := by
  rw [Reader.begin] at call
  obtain ⟨⟨entered,_⟩,move,call⟩ := returned call
  have same := tape.enter move
  cases entered
  · cases Result.ok_injective call; exact same
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact same

theorem SameTape.finish {stop k} (tape : SameTape w r)
    (call : Reader.finish r stop k = .ok q) : SameTape w q := by
  rw [Reader.finish] at call
  obtain ⟨s,leave,call⟩ := returned call
  obtain ⟨o,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨choice,_,call⟩ := returned call
  have prior := tape.exit leave
  have rest : SameTape w {s with owed := o} := prior
  cases choice with
  | Here =>
    obtain ⟨⟨_,_⟩,take,call⟩ := returned call
    cases Result.ok_injective call
    exact (rest.advance take).2
  | Wrong =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,report,call⟩ := returned call
    exact (rest.here report).skip call
  | Leave =>
    obtain ⟨_,_,call⟩ := returned call
    exact rest.here call

theorem SameTape.binding {text id} (tape : SameTape w r)
    (call : Reader.binding r text id = .ok q) : SameTape w q := by
  rw [Reader.binding] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    obtain ⟨_,report,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    have old : SameTape w {r with first_reserved := o} := tape
    have same := old.error report
    exact same
  cases Result.ok_injective call
  exact tape

theorem SameTape.unseparated {item issue} (tape : SameTape w r)
    (call : Reader.unseparated r item issue = .ok q) : SameTape w q := by
  rw [Reader.unseparated] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call; exact tape
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call; exact tape
  obtain ⟨_,_,call⟩ := returned call
  have old : SameTape w {r with reported := some item.span.start} := tape
  dsimp only at call
  split at call
  · obtain ⟨⟨token,_⟩,fill,call⟩ := returned call
    have valid := (old.stand_in fill).1
    cases token
    · exact valid.error call
    cases Result.ok_injective call
    exact valid
  exact old.error call

end RustM4.ParserRoom
