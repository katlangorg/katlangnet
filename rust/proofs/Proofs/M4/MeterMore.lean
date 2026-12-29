import Proofs.M4.MeterLevel
import Proofs.M4.MeterPut

/-! After a row, a comma or semicolon pays for a new list.
A missing separator leaves a loan only when the token is
an unambiguous expression starter in the same scope. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem starter {t} (read : reader.Reader.current r = .ok t)
    (yes : layout.starts t.kind = .ok true) (no : reader.Reader.declares r = .ok false) :
    Ordinary r := by
  refine ⟨t,read,?_,?_,no⟩ <;> cases k : t.kind <;> simp [k,layout.starts,layout.closer] at *

theorem Start.again {m : Parser} {out lines} (h : Start w p q)
    (flow : Flow p.tree p.stack m.tree m.stack i)
    (step : Parser.expression m (.List out lines) = .ok q)
    (empty : key x = []) (none : ¬Due p.input x) (price : i ≤ fee x)
    (hot : clock q.input = clock p.input → Ordinary p.input) : Issued p x q := by
  have amount : fee (.Expr (.List out lines)) = 288 := rfl
  have work := flow.trans (expression step)
  by_cases lt : clock p.input < clock q.input
  · exact paid lt empty work (by rw [amount]; omega)
  have equal := Nat.le_antisymm (Nat.le_of_not_gt lt) h.mono
  intro xs prior
  refine h.borrow empty none work (by rw [amount]; omega) ?_ xs prior
  intro ys after
  exact front (p := p) flow step prior after (h.ordinary equal (hot equal))

theorem past {t t'} (ok : Journal.OnTape w (stamp r))
    (current : reader.Reader.current r = .ok t) (live : t.kind ≠ .EndOfFile)
    (move : Tracked (stamp r) (stamp v)) (take : reader.Reader.advance v = .ok (t',y)) :
    clock r < clock y := by
  by_cases lt : clock r < clock v
  · have step : Tracked (stamp v) (stamp y) := Journal.advance v _ take
    exact lt.trans_le (monotone step)
  have eq := Nat.le_antisymm (Nat.le_of_not_gt lt) (monotone move)
  exact (monotone move).trans_lt (advance (move.bound ok) (still move eq current) live take)

private theorem repeated {m : Parser} {out lines}
    (flow : Flow p.tree p.stack m.tree m.stack 256)
    (step : Parser.expression m (.List out lines) = .ok q)
    (lt : clock p.input < clock m.input) :
    Issued p (.Expr (.More out lines)) q := by
  rw [←queued step] at lt
  exact paid lt rfl (flow.trans (expression step)) (by price_step)

set_option maxHeartbeats 960000 in
theorem more {out lines} (h : Start w p q) (run : expression.Parser.more p out lines = .ok q) :
    Issued p (.Expr (.More out lines)) q := by
  rw [expression.Parser.more.eq_def] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨a,save,run⟩ := returned run
  have spent := (put save).flow p.stack
  obtain ⟨t,read,run⟩ := returned run
  obtain ⟨comma,isComma,run⟩ := returned run
  cases comma
  case true =>
    obtain ⟨cont,_,run⟩ := returned run
    cases cont
    · cases Result.ok_injective run; exact h.closed rfl id spent (by price_step)
    obtain ⟨⟨_,r⟩,take,run⟩ := returned run
    exact repeated (p := p) spent run (advance h.prior read (by simp [token_is isComma]) take)
  obtain ⟨semi,isSemi,run⟩ := returned run
  cases semi
  case true =>
    obtain ⟨r,issue,run⟩ := returned run
    obtain ⟨⟨_,v⟩,take,run⟩ := returned run
    have lt := past h.prior read (by simp [token_is isSemi]) (Journal.error _ _ _ _ issue) take
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨starts,_,run⟩ := returned run
    cases starts
    case true =>
      obtain ⟨head,_,run⟩ := returned run
      cases head
      case false => exact repeated (p := p) spent run lt
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact h.closed rfl id spent (by price_step)
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact h.closed rfl id spent (by price_step)
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' false =>
    obtain ⟨one,_,run⟩ := returned run
    cases one
    case true => cases Result.ok_injective run;exact h.closed rfl id spent (by price_step)
  all_goals
    obtain ⟨starts,yes,run⟩ := returned run
    cases starts
    · cases Result.ok_injective run;exact h.closed rfl id spent (by price_step)
    obtain ⟨decl,no,run⟩ := returned run
    cases decl
    case true => cases Result.ok_injective run;exact h.closed rfl id spent (by price_step)
    obtain ⟨_,_,run⟩ := returned run
    exact h.again spent run rfl id (by price_step) (fun _ => starter read yes no)

end RustM4.ParserRoom.Meter
