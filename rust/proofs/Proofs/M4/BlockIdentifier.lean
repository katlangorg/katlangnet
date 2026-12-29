import Proofs.M4.BlockSpelling

/-! A spelling in primary position supplies the next result. As a
member it preserves the receiver while the dot route is being decided. -/

namespace RustM4.ParserRoom.Blocks.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

variable {p q : Parser} {a b : raw.Tree} {s u : Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

theorem identifier (p : Parser) : Launch p.tree p.stack (grammar.Parser.name p) := by
  intro q run start
  rw [grammar.Parser.name] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨prefixBit,_,run⟩ := returned run
  cases prefixBit
  case' false =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    have prior := start
  case' true =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,marks,run⟩ := returned run
    have prior := (tildes marks).wait start
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case' isTrue =>
      obtain ⟨_,_,run⟩ := returned run
      split at run
      case' isTrue =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    case isTrue.isFalse | isFalse =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact placeholder _ _ _ run prior
  all_goals
    obtain ⟨⟨_,u⟩,marks,run⟩ := returned run
    obtain ⟨v,adjust,run⟩ := returned run
    have mid := (tildes marks).wait prior
    have ready : Tail v.tree v.stack true := by
      split at adjust
      · cases Result.ok_injective adjust;exact mid
      obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust
      exact mid
    obtain ⟨_,_,run⟩ := returned run
    try split at run
    all_goals
      obtain ⟨⟨_,_⟩,read,run⟩ := returned run
      cases Result.ok_injective run
      exact (reference read).active ready

theorem dot_name {t names} (run : grammar.Parser.dot_name p t = .ok (names,q))
    (current : Carry p.tree p.stack p.result) : Carry q.tree q.stack q.result := by
  rw [grammar.Parser.dot_name] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  case' true =>
    obtain ⟨attached,_,run⟩ := returned run
    cases attached
    case true =>
      obtain ⟨⟨_,_⟩,marks,run⟩ := returned run
      have prior := (tildes marks).carry current
      obtain ⟨has,_,run⟩ := returned run
      cases has
      case' true =>
        obtain ⟨same,_,run⟩ := returned run
        cases same
        case true =>
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,_,run⟩ := returned run
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,read,run⟩ := returned run
          cases Result.ok_injective run
          exact (reference read).toRetains.carry prior
      all_goals
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact prior
  all_goals
    obtain ⟨has,_,run⟩ := returned run
    cases has
    case true =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,read,run⟩ := returned run
      cases Result.ok_injective run
      exact (reference read).toRetains.carry current
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact current
    cases Result.ok_injective run
    exact current

end RustM4.ParserRoom.Blocks.Expr
