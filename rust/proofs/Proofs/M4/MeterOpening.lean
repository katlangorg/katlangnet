import Proofs.M4.MeterLevel
import Proofs.M4.JournalOpening

/-! A delimited body allocates one vector and one scope with its
own opens. A bracketed expression instead schedules a list. Both
paths consume their opener before they can schedule any work. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem scope (p : Parser) (body place) :
    Work p.tree p.stack 0 (declarations.Parser.scope p body place) := by
  unfold declarations.Parser.scope
  repeat' charge_step storage_step

theorem new_body {flag} : Work a s 6 (raw.Tree.body a out flag) := by
  rintro ⟨_,_⟩ call
  exact (body call).flow _

theorem block (p : Parser) (body) :
    Work p.tree p.stack 0 (declarations.Parser.start_block p body) := scope _ _ _

theorem parentheses (p : Parser) (body) :
    Work p.tree p.stack 0 (declarations.Parser.start_parentheses p body) := scope _ _ _

theorem delimited (p : Parser) (what) :
    Work p.tree p.stack 11 (expression.Parser.delimited p what) := by
  unfold expression.Parser.delimited
  repeat' charge_step (first
    | apply new_body | apply block | apply parentheses | storage_step)

theorem arguments (p : Parser) (supply) :
    Work p.tree p.stack 11 (expression.Parser.arguments p supply) := by
  unfold expression.Parser.arguments
  repeat' charge_step (apply delimited)

theorem brackets (p : Parser) (lhs) :
    Work p.tree p.stack 290 (expression.Parser.brackets p lhs) := by
  unfold expression.Parser.brackets
  repeat' charge_step storage_step

open Journal

theorem brackets_progress {t lhs} (ok : Journal.OnTape w (stamp p.input))
    (current : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile) :
    Brisk p.input (expression.Parser.brackets p lhs) := by
  rw [expression.Parser.brackets.eq_def]
  apply tick ok current live
  intro _ _
  repeat' first | apply Journal.expr | parse_step

end RustM4.ParserRoom.Meter
