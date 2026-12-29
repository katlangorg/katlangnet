import Proofs.M4.JournalOperators
import Proofs.M4.JournalBody

/-! A clean exit implies a clean entry at every step in the actual
parse. This is independent of the visible diagnostic prefix. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser

variable {p q : Parser} {w : Driver.SourceFile}

theorem travel {t x} (run : Machine.dispatch t p x = .ok q) :
    Tracked (stamp p.input) (stamp q.input) := by
  cases x with
  | Expr f => exact parse_expression p f q run
  | Body f => exact parse_body p t f q run
  | Pattern f => exact parse_pattern p t f q run
  | Exit =>
    cases Result.ok_injective run
    exact .refl _

theorem history (path : Reached w p) :
    Tracked (stamp w.initial.input) (stamp p.input) := by
  induction path with
  | start => exact .refl _
  | next _ _ _ step ih =>
    have moved := travel step
    exact ih.trans moved

theorem dispatch {t x} (run : Machine.dispatch t p x = .ok q) :
    Preserved (stamp p.input) (stamp q.input) := (travel run).toPreserved

theorem reached (path : Reached w p) :
    Preserved (stamp w.initial.input) (stamp p.input) := (history path).toPreserved

theorem each {P : Parser → Prop}
    (initial : Clean (stamp w.initial.input) → P w.initial)
    (action : ∀ {m a s u}, Reached w m → Clean (stamp m.input) → P m →
      katlang_kernel.parser.Stack.pop m.stack = .ok (some a,s) →
      Machine.dispatch w.text {m with stack := s} a = .ok u → Clean (stamp u.input) → P u)
    (path : Reached w p) (ok : Clean (stamp p.input)) : P p := by
  induction path with
  | start => exact initial ok
  | next prior _ pop step ih =>
    have early := (dispatch step).clean ok
    exact action prior early (ih early) pop step ok

end RustM4.ParserRoom.Journal
