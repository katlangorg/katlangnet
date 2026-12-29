import Proofs.M4.MeterValue
import Proofs.M4.UseSpelling

/-! Both Grace spellings first create a reference at depth zero.
Reuse its exact address as the child of the optional wrapper. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem tildes (p : Parser) (t) :
    Work p.tree p.stack 0 (grammar.Parser.tildes p t) := by
  rintro ⟨_,q⟩ run
  have keep := Uses.Expr.tildes run
  change Flow p.tree p.stack q.tree q.stack 0
  rw [keep.tree,keep.stack]
  exact Flow.refl _ _

theorem reject_grace (p : Parser) :
    Work p.tree p.stack 0 (grammar.Parser.reject_grace p) := by
  unfold grammar.Parser.reject_grace
  repeat' charge_step (apply tildes)

theorem reference (p : Parser) (t grace span attached) :
    Work p.tree p.stack 2 (grammar.Parser.reference p t grace span attached) := by
  rintro ⟨n,q⟩ run
  rw [grammar.Parser.reference.eq_def] at run
  obtain ⟨⟨inner,a⟩,make,run⟩ := returned run
  have first := emit make (fun _ => trivial)
  have read := make
  rw [raw.Tree.emit] at read
  have child := (Blocks.push read).2
  split at run
  case' isTrue =>
    split at run
    case' isFalse =>
      split at run
      case isFalse =>
        cases Result.ok_injective run
        exact (first.flow p.stack).raise (by decide)
    all_goals
      obtain ⟨⟨_,_⟩,wrap,run⟩ := returned run
      cases Result.ok_injective run
      exact (first.trans (emit wrap (fun _ => ⟨_,child,le_rfl⟩))).flow p.stack
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact (first.flow p.stack).raise (by decide)

theorem identifier (p : Parser) :
    Work p.tree p.stack 2 (grammar.Parser.name p) := by
  unfold grammar.Parser.name
  repeat' charge_step (first | apply tildes | apply reference | apply placeholder)

theorem dot_name (p : Parser) (t) :
    Work p.tree p.stack 2 (grammar.Parser.dot_name p t) := by
  unfold grammar.Parser.dot_name
  repeat' charge_step (first | apply tildes | apply reference)

end RustM4.ParserRoom.Meter
