import Proofs.M4.MeterChained
import Proofs.M4.MeterLevel
import Proofs.M4.JournalOperators

/-! The first comparison owns its link vector. Appending a link
uses the existing vector. A new comparison frame consumes another
operator before reserving space for the next operand. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

set_option maxHeartbeats 960000 in
theorem comparison {first links previous op} (h : Start w p q)
    (call : expression.Parser.comparison p first links previous op = .ok q) :
    Issued p (.Expr (.Compare first links previous op)) q := by
  rw [expression.Parser.comparison.eq_def] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨r,a,v,d,s,o,lhs,vec,depth⟩,create,call⟩ := returned call
  have ready : Flow p.tree p.stack a s 1 ∧ Tracked (stamp p.input) (stamp r) := by
    cases links
    case some =>
      cases Result.ok_injective create
      exact ⟨(Flow.refl _ _).raise (by decide),Journal.Tracked.refl _⟩
    obtain ⟨⟨_,u⟩,left,create⟩ := returned create
    obtain ⟨⟨_,_⟩,make,create⟩ := returned create
    obtain ⟨_,_,create⟩ := returned create
    cases Result.ok_injective create
    exact ⟨(operand _ _ _ _ left).trans ((chain make).flow _),Journal.operand _ _ _ _ left⟩
  let m : Parser := ⟨r,a,v,d,s,o⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,u⟩,right,call⟩ := returned call
  obtain ⟨b,put,call⟩ := returned call
  have before : Flow p.tree p.stack b u.stack 1 :=
    (ready.1.trans (operand m _ _ _ right)).trans ((link put).flow _)
  have travel : Tracked (stamp p.input) (stamp u.input) :=
    ready.2.trans (Journal.operand m _ _ _ right)
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨t,current,call⟩ := returned call
  obtain ⟨prec,rank,call⟩ := returned call
  split at call
  case' isTrue yes =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨⟨_,v1⟩,take,call⟩ := returned call
      obtain ⟨_,save,call⟩ := returned call
      have live : t.kind ≠ .EndOfFile := by
        intro eof
        rw [eof] at rank
        have zero : prec = 0#usize := (Result.ok_injective rank).symm
        rw [zero] at yes
        exact (by decide : (0#usize : Usize) ≠ 5#usize) yes
      have lt := advance (travel.bound h.prior) current live take
      have eq : q.input = v1 := (queued call).trans (queued save)
      rw [←eq] at lt
      exact paid ((monotone travel).trans_lt lt) rfl
        ((before.trans (expression save)).trans (expression call)) (by price_step)
  all_goals
    exact h.closed rfl id
      (before.trans (chained (p := {u with tree := b}) (by intros;trivial) _ call))
      (by price_step)

end RustM4.ParserRoom.Meter
