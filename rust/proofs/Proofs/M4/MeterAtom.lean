import Proofs.M4.MeterBrisk
import Proofs.M4.MeterBind
import Proofs.M4.JournalPatterns

/-! A nested pattern reserves its close and its first child.
The ten possible starters all consume their leading token. Only
the missing-pattern recovery path can leave the cursor in place. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Journal

set_option maxHeartbeats 960000 in
theorem atom_cost (p : Parser) (text id) :
    Work p.tree p.stack 27 (patterns.Parser.atom p text id) := by
  unfold patterns.Parser.atom
  repeat' charge_step (first
    | apply Meter.missing | apply identifier_binder | apply negative
    | apply Meter.collecting | apply graced | apply Meter.pattern_item | storage_step)

private theorem strict_parser {m : Result Parser} (h : Brisk r m) (get : m = .ok q) :
    clock r < clock q.input := h q get

scoped macro "rest_atom" : tactic => `(tactic|
  first
    | apply Journal.graced_pattern_loop | apply Journal.collecting_loop
    | apply Journal.schedule_pattern | apply Journal.pattern_binding | apply Journal.consume_postfix
    | apply Journal.pattern_item | apply Journal.hole | parse_step)

set_option maxHeartbeats 960000 in
theorem unmoved_atom {text id} (ok : Journal.OnTape w (stamp p.input))
    (call : patterns.Parser.atom p text id = .ok q) (no : clock q.input ≤ clock p.input) :
    Flow p.tree p.stack q.tree q.stack 13 ∧ ¬Meter.Binder p.input := by
  rw [patterns.Parser.atom] at call
  obtain ⟨t,current,call⟩ := returned call
  cases kind : t.kind <;> rw [kind] at call
  case' Identifier => rw [patterns.Parser.identifier_pattern] at call
  case' Minus => rw [patterns.Parser.negative_pattern] at call
  case' Tilde => rw [patterns.Parser.graced_pattern] at call
  case' Star => rw [patterns.Parser.collecting] at call
  case Number | StringLiteral | KeywordFalse | KeywordTrue | Identifier | Minus | Tilde |
      Star | LParen | LBracket =>
    exfalso
    refine Nat.not_lt_of_ge no ?_
    refine strict_parser ?_ call
    apply tick ok current (by simp [kind])
    intro _ _
    repeat' rest_atom
  all_goals
    refine ⟨Meter.missing _ _ _ call,?_⟩
    rintro ⟨x,hit,starts⟩
    cases Result.ok_injective (current.symm.trans hit)
    simp [kind,patterns.starts] at starts

end RustM4.ParserRoom.Meter
