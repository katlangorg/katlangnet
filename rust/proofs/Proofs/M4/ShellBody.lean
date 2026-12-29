import Proofs.M4.ShellGroups
import Proofs.M4.ShellHeaders
import Proofs.M4.ShellOpenList
import Proofs.M4.ShellPublish

/-! A scope continuation retains the same writer. Its assignment
callback will therefore have an ordinary scope when it runs, even
if evaluating the syntax of the right side adds nested assignments. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

set_option maxHeartbeats 640000 in
theorem row (p : Parser) (text) (scope : ScopeState) (clear : Free p.tree scope.body.val) :
    Stays p.tree p.stack (declarations.Parser.row p text scope) := by
  intro q run start
  rw [declarations.Parser.row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨eof,_,run⟩ := returned run
  cases eof
  case true => exact complete_groups p _ q run start
  obtain ⟨closer,_,run⟩ := returned run
  cases closer
  case true =>
    obtain ⟨⟨_,root⟩,_,run⟩ := returned run
    cases root
    · exact complete_groups p _ q run start
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have next := plan _ _ (by exact clear) q run
    exact next start
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨grace,_,run⟩ := returned run
  obtain ⟨⟨u,t,v,c,s,o⟩,move,run⟩ := returned run
  have mid : Moves p.tree p.stack t s := by
    cases grace
    · cases Result.ok_injective move;exact Moves.refl _ _
    obtain ⟨⟨_,_⟩,_,move⟩ := returned move
    obtain ⟨⟨_,_⟩,suf,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    cases Result.ok_injective move
    have applied := consume _ _ _ suf
    exact applied
  have here := mid.old start clear
  obtain ⟨head,_,run⟩ := returned run
  obtain ⟨opening,_,run⟩ := returned run
  cases opening
  case true =>
    have step := begin_open _ _ (by exact here) _ run
    exact mid.trans step start
  obtain ⟨p1,schedule,run⟩ := returned run
  have pushed : Moves t s p1.tree p1.stack := plan _ _ (by exact here) p1 schedule
  have state := mid.trans pushed
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    exact state.trans (expr p1 _ (by trivial) _ run) start
  | Open | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact state start
  | Property | PublicProperty | Clause | PublicClause =>
    exact state.trans (named p1 _ _ _ _ _ run) start
  | Reserved => exact state.trans (reserved_literal p1 _ _ run) start
  | Binding =>
    have next := assignment p1 _ _ (by exact state.old start clear) _ run
    exact state.trans next start

theorem bodies (p : Parser) (text step) (safe : Saved p.tree (.Body step)) :
    Stays p.tree p.stack (declarations.Parser.parse_body p text step) := by
  rw [declarations.Parser.parse_body.eq_def]
  cases step with
  | Assignment => apply finish_assignment;exact safe
  | Scope => apply row;exact safe
  | Property => apply property
  | Head => apply finish_head
  | Clause => apply finish_clause
  | Target => apply open_target
  | More => apply more_targets

end RustM4.ParserRoom.Shells.Pass
