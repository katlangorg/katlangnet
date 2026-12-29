import Proofs.M4.BodyState

/-! Scheduling a property or starting a clause allocates its rows
or pattern list in the production arena. Recovery of a repeated output
marker only consumes tokens and records diagnostics. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

private theorem marker_run : ∀ r, SameTape.Saved w r (Parser.output_marker_loop r) := by
  apply Parser.output_marker_loop.fixpoint_induct
    (motive := fun loop => ∀ r, SameTape.Saved w r (loop r))
  · frame_admissible
  intro loop ih r s run old
  dsimp only at run
  obtain ⟨star,_,run⟩ := returned run
  cases star
  · cases Result.ok_injective run;exact old
  obtain ⟨⟨_,q⟩,take,run⟩ := returned run
  exact ih q s run (old.advance take).2

theorem output_marker {pos clause m} (ok : Safe w d p)
    (run : Parser.output_marker p pos clause = .ok (m,q)) : Safe w d q := by
  rw [Parser.output_marker] at run
  obtain ⟨star,_,run⟩ := returned run
  cases star
  · cases Result.ok_injective run;exact ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  have tape := (ok.tape.advance take).2
  obtain ⟨attached,_,run⟩ := returned run
  obtain ⟨⟨r,_⟩,adjust,run⟩ := returned run
  have mid : SameTape w r := by
    cases attached
    · obtain ⟨_,err,adjust⟩ := returned adjust
      cases Result.ok_injective adjust
      exact tape.error err
    cases Result.ok_injective adjust;exact tape
  obtain ⟨again,_,run⟩ := returned run
  cases again
  · cases Result.ok_injective run;exact ok.input mid
  obtain ⟨_,loop,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,err,run⟩ := returned run
  cases Result.ok_injective run
  exact ok.input ((marker_run _ _ loop mid).error err)

theorem begin_head {table slot first close pub} (ok : Safe w d p)
    (run : groups.Parser.begin_head p table slot first close pub = .ok q) : Safe w d q := by
  rw [groups.Parser.begin_head] at run
  obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,expect,run⟩ := returned run
  obtain ⟨_,plan,run⟩ := returned run
  have state := (ok.input (ok.tape.expect expect)).arena (ok.entries.parameters alloc).1
  have mid := state.plan plan trivial
  obtain ⟨right,_,run⟩ := returned run
  cases right
  · exact mid.item run
  cases Result.ok_injective run;exact mid

theorem named {text scope pub close} (ok : Safe w d p)
    (run : Parser.named p text scope pub close = .ok q) : Safe w d q := by
  rw [Parser.named.eq_def] at run
  obtain ⟨s,visibility,run⟩ := returned run
  have mid : Safe w d s := by
    cases pub
    · cases Result.ok_injective visibility;exact ok
    obtain ⟨⟨_,_⟩,take,visibility⟩ := returned visibility
    cases Result.ok_injective visibility
    exact ok.input (ok.tape.advance take).2
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,binding,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨slot,back⟩,_,run⟩ := returned run
  obtain ⟨dup,_,run⟩ := returned run
  obtain ⟨prop,_,run⟩ := returned run
  obtain ⟨r,issue,run⟩ := returned run
  have before := mid.tape.binding binding
  have once : SameTape w r := by
    cases dup
    · cases Result.ok_injective issue;exact before
    exact before.error issue
  obtain ⟨group,_,run⟩ := returned run
  obtain ⟨u,adjust,run⟩ := returned run
  have valid : SameTape w u := by
    cases group
    · cases Result.ok_injective adjust;exact once
    exact once.error adjust
  obtain ⟨⟨_,_⟩,advance,run⟩ := returned run
  have state := (mid.input (valid.advance advance).2).declarations
    (c := back {slot with property := prop})
  cases close
  case some => exact state.begin_head run
  obtain ⟨⟨_,_⟩,marker,run⟩ := returned run
  have marked := state.output_marker marker
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
  obtain ⟨_,plan,run⟩ := returned run
  obtain ⟨entries,small⟩ := marked.entries.bundle alloc
  have next := (marked.input (marked.tape.advance take).2).arena entries
  exact (next.plan plan small).push run small

end RustM4.ParserRoom.Safe
