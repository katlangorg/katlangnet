import Proofs.M4.NamedProperty
import Proofs.M4.PatternPositions

/-! A recovered clause head can advance to its saved closing index.
Creating a family changes group storage, and its body continuation
carries the address returned by the subsequent bundle allocation. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations.groups

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem find_family {start id} (ok : Safe w d p)
    (run : Parser.find_family p start = .ok (id,q)) : Safe w d q := by
  rw [Parser.find_family] at run
  obtain ⟨⟨slot,_⟩,_,run⟩ := returned run
  simp only [Aeneas.Std.uncurry] at run
  cases h : slot.group <;> rw [h] at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨ok.numbers,ok.tape,⟨ok.entries.nodes,ok.entries.patterns,ok.entries.scopes⟩,ok.frames⟩
  cases Result.ok_injective run
  exact ok.declarations

private theorem to_close (i) : ∀ r,
    Returns (fun out => SameTape w r → out.1 = w.initial.input.tape) (Parser.finish_head_loop r i) := by
  apply Parser.finish_head_loop.fixpoint_induct i
    (motive := fun loop => ∀ r, Returns (fun out => SameTape w r → out.1 = w.initial.input.tape) (loop r))
  · frame_admissible
  intro loop ih r out run tape
  dsimp only at run
  split at run
  · obtain ⟨⟨_,u⟩,advance,run⟩ := returned run
    exact ih u out run (tape.advance advance).2
  cases Result.ok_injective run
  exact tape

private theorem after_close {r k s} (run : reader.Reader.expect r k = .ok s)
    (tape : r.tape = w.initial.input.tape) : SameTape w s := SameTape.expect tape run

theorem finish_head {text start} (ok : Safe w d p)
    (run : Parser.finish_head p text start = .ok q) : Safe w d q := by
  rw [Parser.finish_head] at run
  dsimp only at run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨r,move,run⟩ := returned run
    have old : SameTape w r := by
      split at move
      · obtain ⟨_,_,move⟩ := returned move
        exact ok.tape.here move
      cases Result.ok_injective move;exact ok.tape
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,walk,run⟩ := returned run
    obtain ⟨_,expect,run⟩ := returned run
    have ready := ok.input (after_close expect (to_close _ _ _ walk old))
  case' isFalse =>
    obtain ⟨_,expect,run⟩ := returned run
    have ready := ok.input (ok.tape.expect expect)
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨⟨_,_⟩,_⟩,scan,run⟩ := returned run
    obtain ⟨⟨_,_⟩,marker,run⟩ := returned run
    have mid := (ready.signature scan).output_marker marker
    obtain ⟨_,expectEq,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨r,recovered⟩,adjust,run⟩ := returned run
    have valid : SameTape w r := by
      split at adjust
      · cases Result.ok_injective adjust;exact mid.tape.expect expectEq
      obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust;exact mid.tape.expect expectEq
    obtain ⟨⟨_,_⟩,family,run⟩ := returned run
    have state := (mid.input valid).find_family family
    obtain ⟨⟨s,_⟩,select,run⟩ := returned run
    have chosen : Safe w d s := by
      cases recovered
      · obtain ⟨⟨_,_⟩,_,select⟩ := returned select
        obtain ⟨⟨⟨_,_⟩,_⟩,_,select⟩ := returned select
        cases Result.ok_injective select
        exact state.declarations
      cases Result.ok_injective select;exact state
    obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
    obtain ⟨_,plan,run⟩ := returned run
    obtain ⟨entries,small⟩ := chosen.entries.bundle alloc
    exact ((chosen.arena entries).plan plan small).push run small

end RustM4.ParserRoom.Safe
