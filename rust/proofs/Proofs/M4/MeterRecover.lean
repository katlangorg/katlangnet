import Proofs.M4.MeterMore
import Proofs.M4.MeterValue
import Proofs.M4.JournalSymbols

/-! Recovery at an ordinary token cannot succeed for free.
A missing product requires a terminator. A missing operand before
a declaration requires a head. A real stand-in advances the fill mark. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

set_option maxHeartbeats 960000 in
theorem recover_operand (p : Parser) :
    Work p.tree p.stack 1 (grammar.Parser.recover_operand p) := by
  unfold grammar.Parser.recover_operand
  repeat' charge_step (apply Meter.placeholder)

theorem no_fill {l} (ok : Journal.OnTape w (stamp r))
    (step : reader.Reader.stand_in r l = .ok (none,v)) : v = r := by
  have eq := Recovery.recovered (r := r) (aligned ok).toAligned l
  have same := Result.ok_injective (eq.symm.trans step)
  have miss := congrArg Prod.fst same
  simp only at miss
  rw [miss] at same
  exact (congrArg Prod.snd same).symm

private theorem substitute {l t} (ok : Journal.OnTape w (stamp p.input))
    (fill : reader.Reader.stand_in p.input l = .ok (some t,r))
    (step : expression.Parser.placeholder {p with input := r} t.span = .ok q) :
    clock p.input < clock q.input := by
  exact (filled ok fill).trans_le (monotone (Journal.placeholder {p with input := r} _ _ step))

set_option maxHeartbeats 960000 in
theorem recover_moves (ok : Journal.OnTape w (stamp p.input)) (hot : Ordinary p.input)
    (run : grammar.Parser.recover_operand p = .ok (true,q)) :
    clock p.input < clock q.input := by
  obtain ⟨t,current,live,close,free⟩ := hot
  have eof : lexer.Token.is t .EndOfFile = .ok false := by simpa [Layout.sameKind] using live
  rw [grammar.Parser.recover_operand.eq_def] at run
  obtain ⟨_,read,run⟩ := returned run
  cases Result.ok_injective (current.symm.trans read)
  obtain ⟨prev,_,run⟩ := returned run
  simp only [close,eof,free,bind_ok,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨first,_,run⟩ := returned run
  cases first
  case true =>
    obtain ⟨star,_,run⟩ := returned run
    cases star <;> simp at run
  obtain ⟨check,_,run⟩ := returned run
  cases check
  case' false =>
    obtain ⟨cont,_,run⟩ := returned run
    cases cont
    case false =>
      obtain ⟨star,_,run⟩ := returned run
      cases star <;> simp at run
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨o,v⟩,fill,run⟩ := returned run
    cases o
    · have eq := no_fill ok fill
      subst v
      obtain ⟨star,_,run⟩ := returned run
      cases star <;> simp [free] at run
    obtain ⟨_,step,run⟩ := returned run
    cases Result.ok_injective run
    exact substitute ok fill step

end RustM4.ParserRoom.Meter
