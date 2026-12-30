import Proofs.M4.MeterGroups
import Proofs.M4.MeterOpening

/-! A property or branch adopts a sole block or allocates one body.
Appending the declaration or branch changes no other table length. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations

theorem output_body (p : Parser) (rows) :
    Work p.tree p.stack 10 (declarations.Parser.output_body p rows) := by
  unfold declarations.Parser.output_body
  repeat' charge_step (apply new_body)

theorem put_declaration {id d} : Work a s 0 (raw.Tree.declare a id d) :=
  fun _ get => (declare get).flow _

theorem property (p : Parser) (text owner spelling pub marker rows) :
    Work p.tree p.stack 10 (declarations.Parser.property p text owner spelling pub marker rows) := by
  rw [declarations.Parser.property.eq_def]
  repeat' charge_step (first | apply output_body | apply put_declaration)

theorem finish_clause (p : Parser) (pending) :
    Work p.tree p.stack 10 (groups.Parser.finish_clause p pending) := by
  intro q run
  rw [groups.Parser.finish_clause] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,u⟩,create,run⟩ := returned run
  have mid := output_body p _ _ create
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨clauses,back⟩,changeGroup,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨branches,_,run⟩ := returned run
  have saved := mid.trans ((group_update changeGroup {clauses with branches,marker}).flow u.stack)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact saved
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  split at run
  case isFalse =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact saved
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact saved
  split at run
  · split at run <;> cases Result.ok_injective run <;> exact saved
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact saved

end RustM4.ParserRoom.Meter
