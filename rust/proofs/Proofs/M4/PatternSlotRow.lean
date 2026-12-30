import Proofs.M4.PatternSlotHead
import Proofs.M4.PatternSlotGroups
import Proofs.M4.PatternSlotOpen

/-! Scheduling another row preserves all pending list obligations.
A declaration may start a fresh head or an assignment vector. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

set_option maxHeartbeats 640000 in
theorem row (p : Parser) (text) (scope : ScopeState) :
    Balanced p.tree p.stack (declarations.Parser.row p text scope) := by
  intro q run
  rw [declarations.Parser.row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨eof,_,run⟩ := returned run
  cases eof
  case true => exact complete_groups p _ q run
  obtain ⟨closer,_,run⟩ := returned run
  cases closer
  case true =>
    obtain ⟨⟨_,root⟩,_,run⟩ := returned run
    cases root
    · exact complete_groups p _ q run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have next := plan _ _ (by exact trivial) rfl q run
    exact next
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨grace,_,run⟩ := returned run
  obtain ⟨⟨u,t,v,c,s,o⟩,move,run⟩ := returned run
  have mid : Funded p.tree p.stack t s := by
    cases grace
    · cases Result.ok_injective move;exact Stage.refl _ _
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
    exact mid.trans step
  obtain ⟨p1,schedule,run⟩ := returned run
  have pushed : Funded t s p1.tree p1.stack := plan _ _ (by exact trivial) rfl p1 schedule
  have state := mid.trans pushed
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    exact state.trans (expr p1 _ _ run)
  | Open | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact state
  | Property | PublicProperty | Clause | PublicClause =>
    exact state.trans (named p1 _ _ _ _ _ run)
  | Reserved => exact state.trans (reserved_literal p1 _ _ run)
  | Binding =>
    have next := assignment p1 _ _ _ run
    exact state.trans next

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open declarations

theorem row (p : Parser) (text) (scope : ScopeState) :
    Stays p.tree p.stack (declarations.Parser.row p text scope) :=
  fun q get => (Claims.Pass.row p text scope q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
