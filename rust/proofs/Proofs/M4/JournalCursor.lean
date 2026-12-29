import Proofs.M4.JournalReport

/-! Advancing at end of file does not change the cursor. Stand-ins
can increase the trivia offset without consuming a significant token.
The two coordinates are tracked independently. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

variable {r v : reader.Reader} {p q : Parser} {α β : Type}

private theorem on_tape {t} (call : reader.Reader.advance r = .ok (t,v))
    {w} (ok : OnTape w (stamp r)) : OnTape w (stamp v) := by
  have real : Grammar.Realizes w.s r.tape := by
    rw [show r.tape = w.initial.input.tape from ok.1]
    exact w.start.syntaxPage
  have small : r.at.val ≤ r.tape.end.val := by rw [real.last];exact ok.2
  obtain ⟨step,index⟩ := Recovery.movement (r := r) real.toAligned small
  cases Result.ok_injective (step.symm.trans call)
  exact ⟨ok.1,index.le.trans (Nat.min_le_right _ _)⟩

theorem advance (r : reader.Reader) : Keeps (stamp r) (reader.Reader.advance r) := by
  rintro ⟨t,v⟩ call
  have bounded := @on_tape r v t call
  rw [reader.Reader.advance] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,b⟩,_,call⟩ := returned call
  obtain ⟨u,adjust,call⟩ := returned call
  have before : stamp u = stamp r := by
    cases b
    · cases Result.ok_injective adjust;rfl
    simp only [↓reduceIte] at adjust
    split at adjust
    · obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust
      rfl
    cases Result.ok_injective adjust;rfl
  rw [←before] at bounded ⊢
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call;exact .refl _
  obtain ⟨_,next,call⟩ := returned call
  rw [layout.Index.next] at next
  obtain ⟨_,add,next⟩ := returned next
  cases Result.ok_injective add
  cases Result.ok_injective next
  cases Result.ok_injective call
  exact ⟨⟨(increment _).1,le_rfl,le_rfl,id⟩,rfl,bounded⟩

theorem stand_in (r : reader.Reader) (line) :
    Keeps (stamp r) (reader.Reader.stand_in r line) := by
  rintro ⟨o,v⟩ call
  rw [reader.Reader.stand_in] at call
  obtain ⟨bad,_,call⟩ := returned call
  cases bad with
  | none => cases Result.ok_injective call;exact .refl _
  | some t =>
    have recorded (h : Driver.mark r.fill ≤ Driver.mark (some t.span.start)) :
        Tracked (stamp r) (stamp {r with fill := some t.span.start}) :=
      ⟨⟨le_rfl,h,le_rfl,id⟩,rfl,fun ok => ok⟩
    cases last : r.fill <;> rw [last] at call <;> dsimp only at call
    case' none => have good := recorded (by rw [last];exact Nat.zero_le _)
    case' some k =>
      split at call
      · cases Result.ok_injective call;exact .refl _
      rename_i greater
      have low : k.val < t.span.start.val := by simpa [UScalar.le_equiv] using greater
      have good := recorded (by rw [last];simp only [Driver.mark];omega)
    all_goals
      cases line <;> dsimp only at call
      · cases Result.ok_injective call;exact good
      split at call
      · cases Result.ok_injective call;exact .refl _
      cases Result.ok_injective call
      exact good

theorem here (r : reader.Reader) (issue) : Keeps (stamp r) (reader.Reader.here r issue) := by
  unfold reader.Reader.here
  repeat' first | apply error | journal_step

theorem own (r : reader.Reader) : Keeps (stamp r) (reader.Reader.own r) := by
  unfold reader.Reader.own
  repeat' journal_step

theorem skipped (r : reader.Reader) : Keeps (stamp r) (reader.Reader.skip r) := by
  unfold reader.Reader.skip
  repeat' first | apply advance | apply own | journal_step

end RustM4.ParserRoom.Journal
