import Proofs.M4.MeterMore
import Proofs.M4.MeterValue
import Proofs.M4.JournalSymbols

/-! An unexpected token may be retained when it closes a delimiter
or marks the end. Any other unexpected token must be skipped. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem unexpected (p : Parser) (t) :
    Work p.tree p.stack 1 (grammar.Parser.unexpected p t) := by
  unfold grammar.Parser.unexpected
  repeat' charge_step (apply Meter.placeholder)

theorem junk (p : Parser) (t issue) :
    Work p.tree p.stack 1 (grammar.Parser.junk p t issue) := by
  unfold grammar.Parser.junk
  repeat' charge_step (apply Meter.placeholder)

theorem skipped {t} (ok : Journal.OnTape w (stamp r))
    (current : reader.Reader.current r = .ok t) (live : t.kind ≠ .EndOfFile)
    (move : Tracked (stamp r) (stamp v)) (run : reader.Reader.skip v = .ok y) :
    clock r < clock y := by
  rw [reader.Reader.skip] at run
  obtain ⟨⟨_,u⟩,take,run⟩ := returned run
  exact (past ok current live move take).trans_le (monotone (Journal.own u _ run))

theorem junk_moves {t issue} (ok : Journal.OnTape w (stamp p.input))
    (current : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (step : grammar.Parser.junk p t issue = .ok q) : clock p.input < clock q.input := by
  rw [grammar.Parser.junk] at step
  obtain ⟨v,report,step⟩ := returned step
  obtain ⟨u,skip,step⟩ := returned step
  have move := skipped ok current live (Journal.error _ _ _ _ report) skip
  exact move.trans_le (monotone (Journal.placeholder {p with input := u} _ _ step))

private theorem not_owed {kind} (close : layout.closer kind = .ok false) :
    recovery.Owed.owns r.owed kind = .ok false := by
  cases kind <;> simp [layout.closer,recovery.Owed.owns] at *

theorem unexpected_moves {t} (ok : Journal.OnTape w (stamp p.input)) (hot : Ordinary p.input)
    (read : reader.Reader.current p.input = .ok t)
    (step : grammar.Parser.unexpected p t = .ok q) : clock p.input < clock q.input := by
  obtain ⟨_,current,live,close,_⟩ := hot
  cases Result.ok_injective (read.symm.trans current)
  have eof : lexer.Token.is t .EndOfFile = .ok false := by simpa [Layout.sameKind] using live
  rw [grammar.Parser.unexpected.eq_def] at step
  simp only [not_owed close,close,eof,bind_ok,Bool.false_eq_true,↓reduceIte] at step
  obtain ⟨u,handle,step⟩ := returned step
  obtain ⟨v,report,skip⟩ := returned handle
  have move := skipped ok read live (Journal.error _ _ _ _ report) skip
  exact move.trans_le (monotone (Journal.placeholder {p with input := u} _ _ step))

end RustM4.ParserRoom.Meter
