import Proofs.M4.UseOpenCopy
import Proofs.M4.UseOpenCheck

/-! Transfer the result to the open list once, then either schedule
the next target or normalize and check the whole list. -/

namespace RustM4.ParserRoom.Uses.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations
open Uses.Open (copied_targets)

set_option maxHeartbeats 960000 in
theorem more_targets (p : Parser) (text) (xs : opens.OpenList) :
    Start p (.Body (.More xs)) → ∀ q, opens.Parser.more_targets p text xs = .ok q →
      Tail q.tree q.stack false := by
  intro prior q run
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied_targets
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := checked_targets
  rw [opens.Parser.more_targets] at run
  obtain ⟨n,get,run⟩ := returned run
  obtain ⟨t,write,run⟩ := returned run
  obtain ⟨ys,stack,typed,ok,avail⟩ := prior.last rfl get
  have move := ok.transfer (v := Blocks.direct p.tree n) (fun _ m => List.mem_append_right _ m)
  have spent := move.safe.consume write avail
  have items : Space.bundle ⟨t,ys,[]⟩ xs.items := spent.bundle (move.frame ok.held)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  case' true =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨more,_,run⟩ := returned run
    cases more
    case true =>
      rw [Parser.body] at run
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      have queued := spent.safe.push (x := .Body (.Target xs)) rfl rfl items
      exact ⟨_,Targets.pushed stack push,queued.safe,typed.prepend rfl rfl⟩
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
    obtain ⟨⟨_,tree,_,_,s,_⟩,transfer,run⟩ := returned run
    obtain ⟨normalized,same⟩ := copy xs.items scope.opens 0#usize _ _ _ _ _ _ _ transfer
      ys spent.safe items (spent.safe.opens scope (List.mem_of_getElem? (Blocks.read_body read)))
    have saved : Tail tree s false := ⟨ys,by change s = p.stack at same;rw [same];exact stack,
      normalized.safe,typed⟩
    obtain ⟨⟨_,_,_,_,_,_⟩,inspect,run⟩ := returned run
    have last := check text scope.opens start _ _ inspect saved
    obtain ⟨group,_,run⟩ := returned run
    cases group
    · cases Result.ok_injective run;exact last
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact last

end RustM4.ParserRoom.Uses.Pass
