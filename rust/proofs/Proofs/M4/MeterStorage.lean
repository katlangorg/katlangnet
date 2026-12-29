import Proofs.M4.MeterAssignment
import Proofs.M4.MeterExpressions
import Proofs.M4.MeterList
import Proofs.M4.MeterRow
import Proofs.M4.MeterPatterns
import Proofs.M4.MeterRoute

/-! Close the storage obligation for the production parser. The
meter follows every extracted action, including syntax errors and
early stops, with arbitrary diagnostic capacity and reader profile. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations

theorem parse_body {text task} (h : Start w p q)
    (run : declarations.Parser.parse_body p text task = .ok q) :
    Issued p (.Body task) q := by
  rw [declarations.Parser.parse_body.eq_def] at run
  cases task with
  | Scope scope => exact row h run
  | Target targets => exact target h run
  | More targets => exact more_targets h run
  | Assignment a => exact h.closed rfl id (finish_assignment p text a q run) (by price_step)
  | Head start => exact h.closed rfl id (finish_head p text start q run) (by price_step)
  | Clause pending => exact h.closed rfl id (finish_clause p pending q run) (by price_step)
  | Property owner spelling pub marker rows =>
    exact h.closed rfl id (property p text owner spelling pub marker rows q run) (by price_step)

theorem actions : Actions := by
  intro w p q x h run
  cases x with
  | Expr e => exact parse_expression (e := e) h run
  | Body b => exact parse_body (text := w.text) (task := b) h run
  | Pattern t => exact parse_pattern (text := w.text) (task := t) h run
  | Exit =>
    cases Result.ok_injective run
    exact h.closed rfl id (.refl _ _) (by decide)

theorem parser_storage : Completion.ParserStorage := storage actions

theorem prelude_room {t : Units} {cap profile d}
    (le : t.val.length ≤ 2097152) (read : parser.parse t cap profile = .ok d) :
    4 * (Lowering.allocationCount d + 360) ≤ 3 * Usize.max := room actions le read

end RustM4.ParserRoom.Meter
