import Proofs.M4.AssignmentFamilies
import Proofs.M4.AssignmentHeaders
import Proofs.M4.AssignmentOpenList

/-! A scope row may start a written head, open list or assignment.
A completed assignment is the only body step that consumes a claim. -/

namespace RustM4.ParserRoom.Targets.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

open declarations

theorem reserved_literal (p : Parser) (stop) :
    Stays p.tree p.stack (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' frame_step

theorem consume_postfix (p : Parser) (kind) :
    Stays p.tree p.stack (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' frame_step

set_option maxHeartbeats 640000 in
theorem row {p q : Parser} {text scope} (h : Protected p)
    (run : declarations.Parser.row p text scope = .ok q) : Protected q := by
  rw [declarations.Parser.row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨eof,_,run⟩ := returned run
  cases eof
  case true => exact Flow.carry (complete_groups p _ q run) h
  obtain ⟨closer,_,run⟩ := returned run
  cases closer
  case true =>
    obtain ⟨⟨_,root⟩,_,run⟩ := returned run
    cases root
    · exact Flow.carry (complete_groups p _ q run) h
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have next := plan _ _ (by rfl) q run
    exact Flow.carry next h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨grace,_,run⟩ := returned run
  obtain ⟨⟨u,t,v,c,s,o⟩,move,run⟩ := returned run
  have mid : Protected ⟨u,t,v,c,s,o⟩ := by
    cases grace
    · cases Result.ok_injective move;exact h
    obtain ⟨⟨_,_⟩,_,move⟩ := returned move
    obtain ⟨⟨_,_⟩,suf,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    cases Result.ok_injective move
    have step := consume_postfix _ _ _ suf
    exact Flow.carry (p := p) step h
  obtain ⟨head,_,run⟩ := returned run
  obtain ⟨opening,_,run⟩ := returned run
  cases opening
  case true => exact Flow.carry (begin_open _ _ q run) mid
  obtain ⟨p1,schedule,run⟩ := returned run
  have pushed := plan _ _ (by rfl) p1 schedule
  have state : Protected p1 := Flow.carry pushed mid
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    exact Flow.carry (expr p1 _ q run) state
  | Open | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact state
  | Property | PublicProperty | Clause | PublicClause => exact named state run
  | Reserved => exact Flow.carry (reserved_literal p1 _ q run) state
  | Binding => exact assignment state run

theorem Held.release {p : Parser} {x} (h : Held p.tree p.stack x)
    (quiet : hold x = []) (idle : uses x = []) : Protected p := by
  obtain ⟨xs,prior,ok⟩ := h
  exact ⟨xs,prior,(Guarded.idle quiet idle).mp ok⟩

theorem bodies {p q : Parser} {text step} (h : Held p.tree p.stack (.Body step))
    (run : declarations.Parser.parse_body p text step = .ok q) : Protected q := by
  rw [declarations.Parser.parse_body.eq_def] at run
  cases step
  case Assignment => exact finish_assignment h run
  all_goals have before : Protected p := h.release rfl rfl
  case Scope => exact row before run
  case Property => exact Flow.carry (property p _ _ _ _ _ _ _ run) before
  case Head => exact Flow.carry (finish_head p _ _ _ run) before
  case Clause => exact Flow.carry (finish_clause p _ _ run) before
  case Target => exact Flow.carry (open_target p _ _ run) before
  case More => exact Flow.carry (more_targets p _ _ _ run) before

end RustM4.ParserRoom.Targets.Pass
