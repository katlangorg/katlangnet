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
    (empty : key x = []) (none : ¬Due p.input x) (price : i ≤ minimumFee x)
    (hot : clock q.input = clock p.input → Ordinary p.input) : Issued p x q := by
  have amount : fee (.Expr (.List out lines)) = 288 := rfl
  have work := flow.trans (expression step)
  by_cases lt : clock p.input < clock q.input
  · exact h.advanced lt empty none work (by rw [amount]; omega)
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

/-- A put into a non-open list changes no copy reserve. Otherwise
exactly one pending open list can own its index. -/
private theorem written {lines} (live : r.stopped = false)
    (save : raw.Tree.put a out n = .ok b)
    (before : Funded r a (.Expr (.More out lines) :: xs)) :
    Valid b (keys xs) ∧ total b xs ≤ 380 * clock r + 8 := by
  obtain ⟨ok,i,owed,bound⟩ := before
  rw [cons _ _ _ rfl,owed.zero live id] at bound
  have work : Pays a (keys xs) b (keys xs) (putFee out xs) := by
    unfold putFee
    split
    · exact put save _
    next miss => exact private_put save miss
  obtain ⟨after,cost⟩ := work ok
  simp only [dueFee,total] at bound
  exact ⟨after,by unfold total; omega⟩

private theorem next_list {m : Parser} {lines}
    (h : Start w p q) (save : raw.Tree.put p.tree out n = .ok m.tree)
    (same : m.stack = p.stack) (step : Parser.expression m (.List out lines) = .ok q)
    (hot : clock q.input = clock p.input → Ordinary p.input) :
    Issued p (.Expr (.More out lines)) q := by
  rintro xs stack funds
  obtain ⟨valid,bill⟩ := written h.live save funds
  have cost := expression step
  rw [same] at cost
  obtain ⟨ys,after,work⟩ := cost xs stack
  obtain ⟨final,used⟩ := work valid
  have amount : fee (.Expr (.List out lines)) = 288 := rfl
  by_cases lt : clock p.input < clock q.input
  · exact ⟨ys,after,final,0,.clear,by omega⟩
  have eq := Nat.le_antisymm (Nat.le_of_not_gt lt) h.mono
  rw [←same] at stack
  have owed := front (p := m) (Flow.refl m.tree m.stack) step stack after (h.ordinary eq (hot eq))
  exact ⟨ys,after,final,288,owed,by omega⟩

private theorem repeated {m : Parser} {lines}
    (h : Start w p q) (save : raw.Tree.put p.tree out n = .ok m.tree)
    (same : m.stack = p.stack) (step : Parser.expression m (.List out lines) = .ok q)
    (lt : clock p.input < clock m.input) :
    Issued p (.Expr (.More out lines)) q := by
  rw [←queued step] at lt
  exact next_list h save same step (fun eq => by omega)

set_option maxHeartbeats 960000 in
theorem more {out lines} (h : Start w p q) (run : expression.Parser.more p out lines = .ok q) :
    Issued p (.Expr (.More out lines)) q := by
  rw [expression.Parser.more.eq_def] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨a,save,run⟩ := returned run
  have finish (tree : q.tree = a) (frames : q.stack = p.stack) :
      Issued p (.Expr (.More out lines)) q := by
    intro xs stack before
    obtain ⟨valid,cost⟩ := written h.live save before
    rw [frames,tree]
    have := h.mono
    exact ⟨xs,stack,valid,0,.clear,by omega⟩
  obtain ⟨t,read,run⟩ := returned run
  obtain ⟨comma,isComma,run⟩ := returned run
  cases comma
  case true =>
    obtain ⟨cont,_,run⟩ := returned run
    cases cont
    · cases Result.ok_injective run; exact finish rfl rfl
    obtain ⟨⟨_,r⟩,take,run⟩ := returned run
    exact repeated (m := {p with input := r,tree := a}) h save rfl run
      (advance h.prior read (by simp [token_is isComma]) take)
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
      case false => exact repeated (m := {p with input := v,tree := a}) h save rfl run lt
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact finish rfl rfl
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact finish rfl rfl
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' false =>
    obtain ⟨one,_,run⟩ := returned run
    cases one
    case true => cases Result.ok_injective run;exact finish rfl rfl
  all_goals
    obtain ⟨starts,yes,run⟩ := returned run
    cases starts
    · cases Result.ok_injective run;exact finish rfl rfl
    obtain ⟨decl,no,run⟩ := returned run
    cases decl
    case true => cases Result.ok_injective run;exact finish rfl rfl
    obtain ⟨v,_,run⟩ := returned run
    exact next_list (m := {p with input := v,tree := a}) h save rfl run
      (fun _ => starter read yes no)

end RustM4.ParserRoom.Meter
