import Proofs.M4.MeterMore
import Proofs.M4.JournalOpening

/-! A name consumes its first token before checking its suffix.
Prefix recovery after a misplaced star or negation must also
account for a real advance after reporting the error. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Journal

theorem brisk_run {m : Result Parser} (h : Brisk r m) (call : m = .ok q) :
    clock r < clock q.input := h q call

theorem keep_run {m : Result Parser} (h : Keeps (stamp r) m) (call : m = .ok q) :
    clock r ≤ clock q.input := monotone (h q call)

theorem spelling_progress {t} (ok : Journal.OnTape w (stamp p.input))
    (read : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (step : grammar.Parser.name p = .ok q) : clock p.input < clock q.input := by
  rw [grammar.Parser.name.eq_def] at step
  obtain ⟨_,_,step⟩ := returned step
  obtain ⟨tilde,_,step⟩ := returned step
  cases tilde <;> (
    refine brisk_run ?_ step
    apply tick ok read live
    intro _ _
    repeat' first | apply Journal.tildes | apply Journal.reference | apply Journal.placeholder | parse_step)

theorem delimited_progress {what t} (ok : Journal.OnTape w (stamp p.input))
    (read : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile) :
    Brisk p.input (expression.Parser.delimited p what) := by
  rw [expression.Parser.delimited.eq_def]
  apply tick ok read live
  intro _ _
  repeat' first | apply Journal.expr | apply Journal.start_block | apply Journal.start_parentheses | parse_step

theorem initial_star {t} (ok : Journal.OnTape w (stamp p.input))
    (read : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (step : grammar.Parser.initial_star p t = .ok q) : clock p.input < clock q.input := by
  rw [grammar.Parser.initial_star.eq_def] at step
  obtain ⟨u,report,step⟩ := returned step
  obtain ⟨⟨_,v⟩,take,step⟩ := returned step
  have lt := past ok read live (Journal.error _ _ _ _ report) take
  apply lt.trans_le
  refine keep_run ?_ step
  repeat' first | apply Journal.initial_star_loop | apply Journal.expr | apply Journal.placeholder | parse_step

end RustM4.ParserRoom.Meter
