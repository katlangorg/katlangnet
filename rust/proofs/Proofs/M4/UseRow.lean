import Proofs.M4.UseHead
import Proofs.M4.UseOpening
import Proofs.M4.UsePublishAssign

/-! Row dispatch can inspect a following declaration or schedule
another parse. Neither route reads an earlier expression result. -/

namespace RustM4.ParserRoom.Uses.Pass

open Aeneas.Std katlang_kernel RustM3 parser declarations

theorem close_scope (p : Parser) (scope) :
    Stays p.tree p.stack (groups.Parser.complete_groups p scope) := by
  intro q get
  obtain ⟨good,same⟩ := complete_groups get
  change Moves p.tree p.stack q.tree q.stack
  rw [same]
  exact keep good _

set_option maxHeartbeats 640000 in
theorem row (p : Parser) (text) (scope : ScopeState) :
    Stays p.tree p.stack (declarations.Parser.row p text scope) := by
  intro q run start
  rw [declarations.Parser.row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨eof,_,run⟩ := returned run
  cases eof
  case true => exact close_scope p _ q run start
  obtain ⟨closer,_,run⟩ := returned run
  cases closer
  case true =>
    obtain ⟨⟨_,root⟩,_,run⟩ := returned run
    cases root
    · exact close_scope p _ q run start
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have next := plan _ _ rfl rfl (fun _ => rfl) q run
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
  obtain ⟨head,_,run⟩ := returned run
  obtain ⟨opening,_,run⟩ := returned run
  cases opening
  case true =>
    have step := begin_open _ _ _ run
    exact mid.trans step start
  obtain ⟨p1,schedule,run⟩ := returned run
  have pushed : Moves t s p1.tree p1.stack := plan _ _ rfl rfl (fun _ => rfl) p1 schedule
  have state := mid.trans pushed
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    exact state.trans (expr p1 _ _ _ run) start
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
    have next := assignment p1 _ _ _ run
    exact state.trans next start

end RustM4.ParserRoom.Uses.Pass
