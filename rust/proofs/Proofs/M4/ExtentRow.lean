import Proofs.M4.ExtentHead
import Proofs.M4.ExtentGroups
import Proofs.M4.ExtentTargets
import Proofs.M4.ExtentPending

/-! Rows schedule their next scope before beginning a declaration
or a list. A closing delimiter completes registered groups. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

open declarations

theorem combine {v : parser.Stack} (ab : Moves a s b u) (bc : Moves b u c v) :
    Moves a s c v := fun h => bc (ab h)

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
    refine Extent.plan ?_ run rfl rfl trivial
    exact start
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨grace,_,run⟩ := returned run
  obtain ⟨⟨u,t,v,c,s,o⟩,move,run⟩ := returned run
  have mid : Moves p.tree p.stack t s := by
    cases grace
    · cases Result.ok_injective move;exact fun h => h
    obtain ⟨⟨_,_⟩,_,move⟩ := returned move
    obtain ⟨⟨_,_⟩,suf,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    cases Result.ok_injective move
    have applied := suffix _ _ _ suf
    exact applied
  obtain ⟨head,_,run⟩ := returned run
  obtain ⟨opening,_,run⟩ := returned run
  cases opening
  case true =>
    have step := begin_open _ _ _ run
    exact combine mid step start
  obtain ⟨p1,schedule,run⟩ := returned run
  have pushed : Moves t s p1.tree p1.stack := fun h => Extent.plan h schedule rfl rfl trivial
  have state := combine mid pushed
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    exact combine state (expr p1 _ _ _ run) start
  | Open | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact state start
  | Property | PublicProperty | Clause | PublicClause =>
    exact combine state (named p1 _ _ _ _ _ run) start
  | Reserved => exact combine state (reserved_literal p1 _ _ run) start
  | Binding =>
    have next := assignment p1 _ _ _ run
    exact combine state next start

end Pass

end RustM4.ParserRoom.Extent
