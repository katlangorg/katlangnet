import Proofs.M4.ExpressionUnary

/-! Several body-parser loops return the six components of a parser
separately. Project exactly the state used by their continuations. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

abbrev Components := reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
  Declarations × parser.Stack × Option raw.Node

def assembled (parts : Components) : parser.Parser :=
  ⟨parts.1,parts.2.1,parts.2.2.1,parts.2.2.2.1,parts.2.2.2.2.1,parts.2.2.2.2.2⟩

abbrev SavedParts (w : Driver.SourceFile) (d : raw.Document) (p : parser.Parser) :=
  Returns (fun (parts : Components) => Safe w d p → Safe w d (assembled parts))

theorem declarations {c} (ok : Safe w d p) : Safe w d {p with declarations := c} :=
  ⟨ok.numbers,ok.tape,ok.entries,ok.frames⟩

theorem plan {x} (ok : Safe w d p)
    (run : parser.Parser.body p x = .ok q)
    (valid : BodySlots x) : Safe w d q := ok.body valid run

theorem advance_kind {readerState : reader.Reader} {x r k}
    (check : reader.Reader.is readerState k = .ok true)
    (take : reader.Reader.advance readerState = .ok (x,r)) : x.kind = k := by
  rw [reader.Reader.is] at check
  obtain ⟨t,here,check⟩ := returned check
  rw [Recovery.move _ _ here] at take
  cases Result.ok_injective take
  rw [Layout.sameKind] at check
  exact of_decide_eq_true (Result.ok_injective check)

theorem output_body {rows : raw.Bundle} {i} (ok : Safe w d p)
    (run : Parser.output_body p rows = .ok (i,q))
    (small : rows.val < Usize.max) : Safe w d q := by
  rw [Parser.output_body] at run
  obtain ⟨single,_,run⟩ := returned run
  cases single
  case' some =>
    obtain ⟨e,_,run⟩ := returned run
    cases k : e.form <;> rw [k] at run
    case Block => cases Result.ok_injective run;exact ok
  all_goals
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    cases Result.ok_injective run
    exact ok.arena (ok.entries.body make small)

theorem property {text scope spelling pub marker} {rows : raw.Bundle} (ok : Safe w d p)
    (run : Parser.property p text scope spelling pub marker rows = .ok q)
    (small : rows.val < Usize.max) : Safe w d q := by
  rw [Parser.property.eq_def] at run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  have mid := ok.output_body make small
  obtain ⟨⟨s,_⟩,adjust,run⟩ := returned run
  have state : Safe w d s := by
    cases marker
    · cases Result.ok_injective adjust;exact mid
    obtain ⟨decl,_,adjust⟩ := returned adjust
    obtain ⟨⟨r,_⟩,move,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    have tape : SameTape w r := by
      cases decl
      case true => cases Result.ok_injective move;exact mid.tape
      obtain ⟨_,_,move⟩ := returned move
      obtain ⟨solo,_,move⟩ := returned move
      cases solo
      · cases Result.ok_injective move;exact mid.tape
      obtain ⟨directive,_,move⟩ := returned move
      cases directive
      · cases Result.ok_injective move;exact mid.tape
      obtain ⟨_,err,move⟩ := returned move
      cases Result.ok_injective move
      exact mid.tape.error err
    exact mid.input tape
  obtain ⟨_,put,run⟩ := returned run
  cases Result.ok_injective run
  exact state.arena (state.entries.declare put)

end RustM4.ParserRoom.Safe
