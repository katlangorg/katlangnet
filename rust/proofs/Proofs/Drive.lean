import Proofs.Schedule

/-! Composition rule for the extracted loop. A progress proof specifies
the action removed, proves its actual Rust handler returns, and supplies
the smaller derivation for the remaining work. There is no clock in the
production parser or in these equations. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel parser RustM2

variable {m q : Parser} {s : Stack} {text : Text} {a : Action} {xs : List Action}

def dispatch (text : Text) (m : Parser) : Action → Result Parser
  | .Expr step => expression.Parser.parse_expression m step
  | .Body step => declarations.Parser.parse_body m text step
  | .Pattern task => patterns.Parser.parse_pattern m text task
  | .Exit => .ok {m with input := Recovery.over m.input 1#usize}

theorem reduce (text : Text) (live : m.input.stopped = false)
    (get : Stack.pop m.stack = .ok (some a,s))
    (ok : dispatch text {m with stack := s} a = .ok q) :
    Parser.drive m text = Parser.drive q text := by
  unfold Parser.drive
  rw [Parser.drive_loop]
  simp [live,get]
  cases a with
  | Expr step | Body step | Pattern step =>
    simp only [dispatch] at ok
    simp [ok]
  | Exit =>
    simp [dispatch] at ok
    subst q
    simp [(Recovery.exit _ _).1]

theorem return_empty (text : Text) (h : Pending m.stack []) :
    Parser.drive m text = .ok m := by
  unfold Parser.drive
  rw [Parser.drive_loop]
  split
  · simp
  simp [done h]

theorem return_stop (text : Text) (h : m.input.stopped = true) :
    Parser.drive m text = .ok m := by
  unfold Parser.drive
  rw [Parser.drive_loop]
  rw [ite_eq_left h]
  simp

theorem nextFrame (text : Text) (live : m.input.stopped = false)
    (h : Pending m.stack (a::xs)) :
    ∃ r, Pending r xs ∧ ∀ q, dispatch text {m with stack := r} a = .ok q →
      Parser.drive m text = Parser.drive q text := by
  obtain ⟨r,get,ok⟩ := pop h
  exact ⟨r,ok,fun _ => reduce text live get⟩

end RustM3.Machine
