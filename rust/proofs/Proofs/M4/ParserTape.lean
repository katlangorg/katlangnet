import Proofs.M4.ParserSteps
import Proofs.Driver.PatternSite

/-! Literal addresses used by lowering come from the original tape.
The spelling of a string is its content span, while a name uses the
whole token. Keep the two bounds distinct on the recovery path too. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3

variable {w : Driver.SourceFile} {r : reader.Reader} {x : lexer.Token}

structure OnTape (w : Driver.SourceFile) (x : lexer.Token) : Prop where
  source : Words.Within w.text x.span
  number : x.kind = .Number → ∀ i, x.payload = .Number i → i.val < w.initial.numbers.val.length
  string : x.kind = .StringLiteral → ∀ s, x.payload = .Content s → Words.Within w.text s

theorem on_tape (mem : x ∈ w.initial.input.tape.tokens.val) : OnTape w x := by
  obtain ⟨le,endAt,_⟩ := (Location.page w.start.lexical (by rfl)).1.1 _ mem
  refine ⟨⟨le,endAt⟩,?_,?_⟩
  · intro kind i hit
    obtain ⟨j,num,size⟩ := (Driver.payloads w.start.lexical _ mem).1 kind
    rw [hit] at num
    cases num
    simpa using size
  intro kind s hit
  obtain ⟨_,order,upper⟩ := Driver.contentsInside w.start.lexical x mem kind hit
  exact ⟨order,upper.trans endAt⟩

def SameTape (w : Driver.SourceFile) (r : reader.Reader) : Prop :=
  r.tape = w.initial.input.tape

theorem SameTape.at_index (tape : SameTape w r) {i}
    (read : layout.Tape.at r.tape i = .ok x) : OnTape w x := by
  rw [tape,w.start.syntaxPage.toAligned.token] at read
  cases Result.ok_injective read
  exact on_tape (Driver.member w _)

theorem SameTape.current (tape : SameTape w r)
    (read : reader.Reader.current r = .ok x) : OnTape w x :=
  tape.at_index read

theorem SameTape.previous (tape : SameTape w r)
    (read : reader.Reader.prev r = .ok x) : OnTape w x := by
  rw [reader.Reader.prev,tape,w.start.syntaxPage.toAligned.previous] at read
  cases Result.ok_injective read
  apply on_tape
  unfold Layout.Aligned.left
  split
  · unfold Layout.Aligned.missed
    cases (w.start.syntaxPage.toAligned.cell r.at.val).bad with
    | none => exact Driver.member w _
    | some i =>
      simp only [Option.bind]
      cases h : w.initial.input.tape.tokens.val[i.val]? with
      | none => exact Driver.member w _
      | some t => exact List.mem_of_getElem? h
  exact Driver.member w _

theorem SameTape.advance {q} (tape : SameTape w r)
    (read : reader.Reader.advance r = .ok (x,q)) : OnTape w x ∧ SameTape w q := by
  have align : Layout.Aligned w.s.page r.tape := by rw [tape];exact w.start.syntaxPage.toAligned
  have here := Recovery.current align
  rw [Recovery.move _ _ here] at read
  cases Result.ok_injective read
  exact ⟨tape.current here,tape⟩

theorem SameTape.skip {q} (tape : SameTape w r)
    (read : reader.Reader.skip r = .ok q) : SameTape w q := by
  have align : Layout.Aligned w.s.page r.tape := by rw [tape];exact w.start.syntaxPage.toAligned
  rw [Recovery.skipped align] at read
  cases Result.ok_injective read
  exact tape

end RustM4.ParserRoom
