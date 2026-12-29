import Proofs.M4.OpenLoops

/-! A continuation either schedules another target at the saved
offset or closes the list. Cover all six closing paths, including
the ones that consume malformed separators. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations.opens

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

set_option maxHeartbeats 960000 in
theorem more_targets {xs : OpenList} {text} (ok : Safe w d p)
    (run : Parser.more_targets p text xs = .ok q)
    (small : xs.items.val < Usize.max) : Safe w d q := by
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied_targets (w := w) (d := d)
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := checked_targets (w := w) (d := d)
  rw [Parser.more_targets] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,put,run⟩ := returned run
  have mid := ok.arena (ok.entries.put put)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  case' true =>
    obtain ⟨⟨_,_⟩,take,run⟩ := returned run
    have tape := (ok.tape.advance take).2
    obtain ⟨more,_,run⟩ := returned run
    cases more
    case true => exact (mid.input tape).plan run small
    obtain ⟨⟨bad,_⟩,stand,run⟩ := returned run
    obtain ⟨r,move,run⟩ := returned run
    have valid : SameTape w r := by
      have prior := (tape.stand_in stand).1
      cases bad
      · exact prior.error move
      cases Result.ok_injective move;exact prior
    obtain ⟨_,own,run⟩ := returned run
    have ready := mid.input (valid.own own)
    have copy := c0
    have check := v1
  case' false =>
    obtain ⟨same,_,run⟩ := returned run
    cases same
    case' false =>
      have ready := mid
      have copy := c11
      have check := v12
    case' true =>
      obtain ⟨eof,_,run⟩ := returned run
      cases eof
      case' true =>
        have ready := mid
        have copy := c2
        have check := v3
      case' false =>
        obtain ⟨close,_,run⟩ := returned run
        cases close
        case' true =>
          have ready := mid
          have copy := c4
          have check := v5
        case' false =>
          obtain ⟨semi,_,run⟩ := returned run
          cases semi
          case' true =>
            obtain ⟨_,here,run⟩ := returned run
            obtain ⟨⟨_,_⟩,take,run⟩ := returned run
            obtain ⟨_,own,run⟩ := returned run
            have ready := mid.input (((ok.tape.here here).advance take).2.own own)
            have copy := c6
            have check := v7
          case' false =>
            obtain ⟨⟨bad,_⟩,stand,run⟩ := returned run
            obtain ⟨r,move,run⟩ := returned run
            have valid : SameTape w r := by
              have prior := (ok.tape.stand_in stand).1
              cases bad
              · exact prior.here move
              cases Result.ok_injective move;exact prior
            obtain ⟨_,stars,run⟩ := returned run
            obtain ⟨_,own,run⟩ := returned run
            have ready := mid.input ((open_stars _ _ stars valid).own own)
            have copy := c9
            have check := v10
  all_goals
    obtain ⟨scope,_,run⟩ := returned run
    obtain ⟨start,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_,_,_⟩,transfer,run⟩ := returned run
    have normalized := copy xs.items scope.opens 0#usize _ _ _ _ _ _ _ transfer ready
    obtain ⟨⟨_,_,_,_,_,_⟩,inspect,run⟩ := returned run
    have checked := check text scope.opens start _ _ inspect normalized
    obtain ⟨group,_,run⟩ := returned run
    cases group
    · cases Result.ok_injective run;exact checked
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,err,run⟩ := returned run
    cases Result.ok_injective run
    exact checked.input (checked.tape.error err)

end RustM4.ParserRoom.Safe
