import Proofs.M4.ExtentOpenLoops
import Proofs.M4.ExtentPending

/-! At a comma the scratch list can remain pending. Every
other exit copies the list into a disjoint destination before
checking its targets and restoring the enclosing context. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

open declarations
open Path (checked_targets copied_targets)

set_option maxHeartbeats 960000 in
theorem more_targets (p : Parser) (text) (xs : opens.OpenList) :
    Start p (.Body (.More xs)) → ∀ q, opens.Parser.more_targets p text xs = .ok q →
      Idle q.tree q.stack := by
  intro prior q run
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied_targets
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := checked_targets
  rw [opens.Parser.more_targets] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨t,write,run⟩ := returned run
  have mid := Waiting.write prior write
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  case' true =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨more,_,run⟩ := returned run
    cases more
    case true =>
      exact Waiting.next mid run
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
    obtain ⟨space,apart⟩ := mid.release
    have mem := List.mem_of_getElem? (Blocks.read_body read)
    have normalized := copy xs.items scope.opens 0#usize _ _ _ _ _ _ _ transfer
      scope mem rfl (apart _ mem) space
    obtain ⟨⟨_,_,_,_,_,_⟩,inspect,run⟩ := returned run
    have checked := check text scope.opens start _ _ inspect
    have last := checked.moves normalized
    obtain ⟨group,_,run⟩ := returned run
    cases group
    · cases Result.ok_injective run;exact last
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact last

end Pass

end RustM4.ParserRoom.Extent
