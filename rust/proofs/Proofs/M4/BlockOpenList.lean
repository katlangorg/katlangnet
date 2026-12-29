import Proofs.M4.BlockOpenLoops

/-! Transfer the result to the open list once, then either schedule
the next target or normalize and check the whole list. -/

namespace RustM4.ParserRoom.Blocks.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations
open Path (checked_targets copied_targets)

set_option maxHeartbeats 960000 in
theorem more_targets (p : Parser) (text) (xs : opens.OpenList) :
    Start p (.Body (.More xs)) → ∀ q, opens.Parser.more_targets p text xs = .ok q →
      Tail q.tree q.stack false := by
  intro prior q run
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied_targets
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := checked_targets
  rw [opens.Parser.more_targets] at run
  obtain ⟨_,get,run⟩ := returned run
  obtain ⟨t,write,run⟩ := returned run
  have mid : Tail t p.stack false := prior.consume rfl rfl get write
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  case' true =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨more,_,run⟩ := returned run
    cases more
    case true =>
      exact Tail.plan run mid rfl rfl
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have copy := c0
    have check := v1
  case' false =>
    obtain ⟨same,_,run⟩ := returned run
    cases same
    case' false =>
      have copy := c11
      have check := v12
    case' true =>
      obtain ⟨eof,_,run⟩ := returned run
      cases eof
      case' true =>
        have copy := c2
        have check := v3
      case' false =>
        obtain ⟨close,_,run⟩ := returned run
        cases close
        case' true =>
          have copy := c4
          have check := v5
        case' false =>
          obtain ⟨semi,_,run⟩ := returned run
          cases semi
          case' true =>
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨⟨_,_⟩,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            have copy := c6
            have check := v7
          case' false =>
            obtain ⟨⟨_,_⟩,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            have copy := c9
            have check := v10
  all_goals
    obtain ⟨scope,read,run⟩ := returned run
    obtain ⟨start,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_,_,_⟩,transfer,run⟩ := returned run
    have normalized := copy xs.items scope.opens 0#usize _ _ _ _ _ _ _ transfer
      scope (List.mem_of_getElem? (read_body read)) rfl
    obtain ⟨⟨_,_,_,_,_,_⟩,inspect,run⟩ := returned run
    have checked := check text scope.opens start _ _ inspect
    have last := (Path.Fixed.trans normalized checked).moves mid
    obtain ⟨group,_,run⟩ := returned run
    cases group
    · cases Result.ok_injective run;exact last
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact last

end RustM4.ParserRoom.Blocks.Pass
