import Proofs.M4.ParserTape

/-! Reader updates can change the cursor, error history, depth and
recovery state. The original tape still justifies all spelling and
literal addresses, including bad tokens used to fill missing syntax. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 reader

variable {w : Driver.SourceFile} {r q : Reader} {x : lexer.Token}

theorem SameTape.next (tape : SameTape w r) (read : Reader.next r = .ok x) :
    OnTape w x := by
  rw [Reader.next] at read
  obtain ⟨_,_,read⟩ := returned read
  exact tape.at_index read

theorem SameTape.before (tape : SameTape w r) {i}
    (read : layout.Tape.before r.tape i = .ok (some x)) : OnTape w x := by
  rw [tape,w.start.syntaxPage.toAligned.bad] at read
  have found := Result.ok_injective read
  cases h : (w.start.syntaxPage.toAligned.cell i.val).bad with
  | none => simp [h] at found
  | some j =>
    simp [h] at found
    exact on_tape (List.mem_of_getElem? found)

theorem SameTape.stand_in {line o} (tape : SameTape w r)
    (call : Reader.stand_in r line = .ok (o,q)) :
    SameTape w q ∧ ∀ t, o = some t → OnTape w t := by
  rw [Reader.stand_in] at call
  obtain ⟨p,read,call⟩ := returned call
  cases p with
  | none => cases Result.ok_injective call; exact ⟨tape,by simp⟩
  | some t =>
    have valid := tape.before read
    cases filled : r.fill <;> rw [filled] at call <;> cases line <;> dsimp only at call <;> try split_ifs at call
    all_goals
      cases Result.ok_injective call
      refine ⟨tape,?_⟩
      intro y eq
      first | contradiction | (cases eq;exact valid)

theorem SameTape.error {issue pos} (tape : SameTape w r)
    (call : Reader.error r issue pos = .ok q) : SameTape w q := by
  rw [Reader.error] at call
  split at call
  · cases Result.ok_injective call; exact tape
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact tape

theorem SameTape.warn {issue pos} (tape : SameTape w r)
    (call : Reader.warn r issue pos = .ok q) : SameTape w q := by
  rw [Reader.warn] at call
  split at call
  · cases Result.ok_injective call; exact tape
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact tape

theorem SameTape.here {issue} (tape : SameTape w r)
    (call : Reader.here r issue = .ok q) : SameTape w q := by
  rw [Reader.here] at call
  obtain ⟨_,_,call⟩ := returned call
  exact tape.error call

theorem SameTape.own (tape : SameTape w r) (call : Reader.own r = .ok q) :
    SameTape w q := by
  rw [Reader.own] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact tape

theorem SameTape.expect {k} (tape : SameTape w r)
    (call : Reader.expect r k = .ok q) : SameTape w q := by
  rw [Reader.expect] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨⟨_,_⟩,take,call⟩ := returned call
    cases Result.ok_injective call
    exact (tape.advance take).2
  exact tape.here call

theorem SameTape.reject {op} (tape : SameTape w r)
    (call : Reader.reject_chain r op = .ok q) : SameTape w q := by
  rw [Reader.reject_chain] at call
  obtain ⟨_,issue,call⟩ := returned call
  cases Result.ok_injective call
  have same := tape.error issue
  exact same

end RustM4.ParserRoom
