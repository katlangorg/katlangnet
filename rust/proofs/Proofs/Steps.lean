import Proofs.Drive
import Proofs.Grouping
import Proofs.Substitution
import Proofs.Split
import Proofs.Finish

/-! A sequence of frame reductions is proved for every backing store
with the indicated pending actions. Replace the residual loop by a
finished or a stopped state to obtain a total evaluation. Handler
premises are discharged by unfolding the extracted handler, including
the intermediate stack writes. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel lexer parser reader declarations expression RustM2

def Steps (text : Text) (m : Parser) (xs : List Action) (q : Parser) (ys : List Action) :=
  ∀ s, Pending s xs → ∃ t, Pending t ys ∧
    Parser.drive {m with stack := s} text = Parser.drive {q with stack := t} text

variable {m q r : Parser} {text : Text} {a : Action} {xs ys zs : List Action}

theorem Steps.refl (text : Text) (m : Parser) (xs : List Action) : Steps text m xs m xs :=
  fun s h => ⟨s,h,rfl⟩

theorem Steps.trans (one : Steps text m xs q ys) (two : Steps text q ys r zs) : Steps text m xs r zs := by
  intro s h
  obtain ⟨u,i,a⟩ := one s h
  obtain ⟨v,j,b⟩ := two u i
  exact ⟨v,j,a.trans b⟩

theorem Steps.single (live : m.input.stopped = false)
    (step : ∀ s, Pending s xs → ∃ t, Pending t ys ∧
      dispatch text {m with stack := s} a = .ok {q with stack := t}) :
    Steps text m (a::xs) q ys := by
  intro s h
  obtain ⟨u,i,f⟩ := nextFrame (m := {m with stack := s}) text live h
  obtain ⟨v,j,g⟩ := step u i
  exact ⟨v,j,f _ g⟩

theorem Steps.keep (live : m.input.stopped = false)
    (step : ∀ s, Pending s xs → dispatch text {m with stack := s} a = .ok {q with stack := s}) :
    Steps text m (a::xs) q xs :=
  Steps.single live fun s h => ⟨s,h,step s h⟩

theorem Steps.finished (run : Steps text m xs q []) (h : Pending m.stack xs) :
    ∃ t, Pending t [] ∧ Parser.drive m text = .ok {q with stack := t} := by
  obtain ⟨t,i,f⟩ := run m.stack h
  exact ⟨t,i,f.trans (return_empty text i)⟩

theorem Steps.stopped (run : Steps text m xs q ys) (h : Pending m.stack xs)
    (end' : q.input.stopped = true) :
    ∃ t, Pending t ys ∧ Parser.drive m text = .ok {q with stack := t} := by
  obtain ⟨t,i,f⟩ := run m.stack h
  exact ⟨t,i,f.trans (return_stop text end')⟩

theorem exit (live : m.input.stopped = false) :
    Steps text m (.Exit::xs) {m with input := Recovery.over m.input 1#usize} xs :=
  Steps.keep live fun _ _ => rfl

theorem pairOfExits (live : m.input.stopped = false) :
    Steps text m (.Exit::.Exit::xs)
      {m with input := Recovery.over (Recovery.over m.input 1#usize) 1#usize} xs :=
  (exit live).trans (exit (m := {m with input := Recovery.over m.input 1#usize}) live)

theorem rows (live : m.input.stopped = false) (b : raw.Bundle) (lines : Lines)
    (space : xs.length+2 ≤ Usize.max) :
    Steps text m (.Expr (.List b lines)::xs) m
      (.Expr (.Expression 0#usize)::.Expr (.More b lines)::xs) := by
  apply Steps.single live
  intro s h
  obtain ⟨s₁,get,i⟩ := push h (.Expr (.More b lines)) (by omega)
  obtain ⟨s₂,put,j⟩ := push i (.Expr (.Expression 0#usize)) (by simp;omega)
  exact ⟨s₂,j,by simp [dispatch,Parser.parse_expression,Parser.expression,get,put]⟩

end RustM3.Machine
