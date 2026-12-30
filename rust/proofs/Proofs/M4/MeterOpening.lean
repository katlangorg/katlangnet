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

theorem new_body {flag} : Work a s 10 (raw.Tree.body a out flag) := by
  rintro ⟨_,_⟩ call
  exact (body call).flow _

theorem block (p : Parser) (body) :
    Work p.tree p.stack 0 (declarations.Parser.start_block p body) := scope _ _ _

theorem parentheses (p : Parser) (body) :
    Work p.tree p.stack 0 (declarations.Parser.start_parentheses p body) := scope _ _ _

theorem delimited (p : Parser) (what) :
    Work p.tree p.stack 18 (expression.Parser.delimited p what) := by
  unfold expression.Parser.delimited
  repeat' charge_step (first
    | apply new_body | apply block | apply parentheses | storage_step)

theorem arguments (p : Parser) (supply) :
    Work p.tree p.stack 18 (expression.Parser.arguments p supply) := by
  unfold expression.Parser.arguments
  repeat' charge_step (apply delimited)

theorem brackets (p : Parser) (lhs) :
    Work p.tree p.stack 291 (expression.Parser.brackets p lhs) := by
  unfold expression.Parser.brackets
  repeat' charge_step storage_step

/-- The list just allocated by a bracket cannot be one of the
outer open lists. No part of its next put can pay for dot copies. -/
theorem fresh_brackets (p : Parser) (lhs) :
    Work p.tree p.stack 35 (expression.Parser.brackets p lhs) := by
  intro q call
  rw [expression.Parser.brackets.eq_def] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨go,_⟩,_,call⟩ := returned call
  cases go
  · cases Result.ok_injective call
    exact (Flow.refl _ _).raise (Nat.zero_le _)
  obtain ⟨⟨items,b⟩,make,call⟩ := returned call
  obtain ⟨m,frame,call⟩ := returned call
  rw [Parser.expression] at frame
  obtain ⟨_,push,frame⟩ := returned frame
  cases Result.ok_injective frame
  obtain ⟨empty,_,call⟩ := returned call
  cases empty
  · rw [Parser.expression] at call
    obtain ⟨_,top,call⟩ := returned call
    cases Result.ok_injective call
    intro xs stack
    refine ⟨_,Targets.pushed (Targets.pushed stack push) top,?_⟩
    intro valid
    have free : items.val ∉ keys xs := fun mem =>
      Nat.not_lt_of_ge (Blocks.bundle make).2.1.ge (valid.guarded.2.1 _ mem)
    obtain ⟨next,bill⟩ := bundle make _ valid
    refine ⟨next,?_⟩
    rw [cons _ _ _ rfl,cons _ _ _ rfl]
    have levy : putFee items (.Expr (.Brackets lhs items p.input.at) :: xs) = 0 := by
      change (if items.val ∈ keys xs then 256 else 0) = 0
      exact ite_eq_right free
    simp only [dueFee,fee,levy]
    change (total b xs + 1 + (32 + 0) : Nat) ≤ total p.tree xs + 35
    unfold total
    omega
  cases Result.ok_injective call
  exact (((bundle make).flow p.stack).trans (Flow.plan _ push rfl)).raise (by price_step)

open Journal

theorem brackets_progress {t lhs} (ok : Journal.OnTape w (stamp p.input))
    (current : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile) :
    Brisk p.input (expression.Parser.brackets p lhs) := by
  rw [expression.Parser.brackets.eq_def]
  apply tick ok current live
  intro _ _
  repeat' first | apply Journal.expr | parse_step

end RustM4.ParserRoom.Meter
