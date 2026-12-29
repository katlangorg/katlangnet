import Proofs.M4.ParserHandlers
import Proofs.M4.PatternLoops

/-! Binding and recovery both write a pattern. A hole carries no
spelling. A real binding uses the checked span even when the reader
has already reported a reserved name. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.patterns

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem input {r} (ok : Safe w d p) (old : SameTape w r) :
    Safe w d {p with input := r} := ⟨ok.numbers,old,ok.entries,ok.frames⟩

theorem hole {i} (ok : Safe w d p) (call : Parser.hole p i = .ok q) :
    Safe w d q := by
  rw [Parser.hole] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,put,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨ok.numbers,ok.tape,ok.entries.push_pattern put trivial,ok.frames⟩

theorem binding {t i pos b} (ok : Safe w d p) (inside : Words.Within w.text pos)
    (call : Parser.binding p t i pos b = .ok q) : Safe w d q := by
  rw [Parser.binding] at call
  obtain ⟨_,report,call⟩ := returned call
  obtain ⟨_,put,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨ok.numbers,ok.tape.binding report,ok.entries.push_pattern put inside,ok.frames⟩

theorem schedule {step} (ok : Safe w d p) (valid : ActionSlots w.text (.Pattern step))
    (call : Parser.schedule_pattern p step = .ok q) : Safe w d q := by
  rw [Parser.schedule_pattern] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨ok.numbers,ok.tape,ok.entries,ok.frames.push push valid⟩

theorem item {i} (ok : Safe w d p)
    (call : Parser.pattern_item p i = .ok q) : Safe w d q := by
  rw [Parser.pattern_item] at call
  obtain ⟨_,more,atom⟩ := returned call
  have next := ok.schedule (step := .More i) trivial more
  exact next.schedule (step := .Atom i) trivial atom

theorem suffix {k b} (ok : Safe w d p)
    (call : Parser.consume_postfix p k = .ok (b,q)) : Safe w d q := by
  rw [Parser.consume_postfix] at call
  obtain ⟨_,move,call⟩ := returned call
  cases Result.ok_injective call
  exact ok.input (SameTape.suffix_loop k _ _ move ok.tape)

theorem close_pattern {i start errors} {items : raw.Patterns} (ok : Safe w d p)
    (small : items.val < Usize.max)
    (call : Parser.pattern_close p i items start errors = .ok q) : Safe w d q := by
  rw [Parser.pattern_close] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨sequence,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨r,finish,call⟩ := returned call
  have tape := ok.tape.expect finish
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨span,_,call⟩ := returned call
  cases sequence
  · obtain ⟨_,put,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨ok.numbers,tape,ok.entries.push_pattern put small,ok.frames⟩
  obtain ⟨next,adjust,call⟩ := returned call
  obtain ⟨_,put,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨ok.numbers,?_,ok.entries.push_pattern put small,ok.frames⟩
  cases span
  · cases Result.ok_injective adjust;exact tape
  obtain ⟨_,_,adjust⟩ := returned adjust
  split at adjust
  · obtain ⟨_,_,adjust⟩ := returned adjust
    split at adjust
    · obtain ⟨_,_,adjust⟩ := returned adjust
      obtain ⟨b,_,adjust⟩ := returned adjust
      cases b
      · exact tape.error adjust
      cases Result.ok_injective adjust
      exact tape
    cases Result.ok_injective adjust
    exact tape
  cases Result.ok_injective adjust
  exact tape

end RustM4.ParserRoom.Safe
