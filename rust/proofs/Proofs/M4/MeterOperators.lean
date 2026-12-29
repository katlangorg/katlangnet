import Proofs.M4.MeterLevel

/-! An infix operator pays for its continuation and the next
operand only if the parser actually consumes the operator. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem power (h : Start w p q) (run : expression.Parser.power p = .ok q) :
    Issued p (.Expr .Power) q := by
  rw [expression.Parser.power] at run
  obtain ⟨caret,yes,run⟩ := returned run
  cases caret
  · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by decide)
  obtain ⟨cont,_,run⟩ := returned run
  cases cont
  · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by decide)
  obtain ⟨t,current,kind⟩ := current_when yes
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,r⟩,take,run⟩ := returned run
  obtain ⟨_,first,last⟩ := returned run
  have moved := advance h.prior current (by simp [kind]) take
  have eq : q.input = r := (queued last).trans (queued first)
  rw [←eq] at moved
  exact paid moved rfl ((expression first).trans (expression last)) (by price_step)

theorem operators {min} (h : Start w p q)
    (run : expression.Parser.operators p min = .ok q) :
    Issued p (.Expr (.Operators min)) q := by
  rw [expression.Parser.operators] at run
  obtain ⟨t,current,run⟩ := returned run
  obtain ⟨prec,rank,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by price_step)
  next nonzero =>
    have live : t.kind ≠ .EndOfFile := by
      intro endToken
      rw [endToken] at rank
      exact nonzero (Result.ok_injective rank).symm
    split at run
    · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by price_step)
    obtain ⟨cont,_,run⟩ := returned run
    cases cont
    · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by price_step)
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,r⟩,take,run⟩ := returned run
    obtain ⟨m,first,run⟩ := returned run
    obtain ⟨u,second,run⟩ := returned run
    obtain ⟨_,_,last⟩ := returned run
    have moved := advance h.prior current live take
    split at second <;> (
      have eq : q.input = r := (queued last).trans ((queued second).trans (queued first))
      rw [←eq] at moved
      exact paid moved rfl (((expression first).trans (expression second)).trans (expression last))
        (by price_step))

end RustM4.ParserRoom.Meter
