import Proofs.M4.ExtentSpelling

/-! Read both Grace spellings and keep any fallback emitted
at a dot. An error that produces no name needs no address. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Expr

open Targets.Pass (View)
open Blocks (consumes produces)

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
    have ready : Wait v.tree v.stack := by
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
    (current : Carry p.tree p.stack) : Carry q.tree q.stack ∧
      ∀ pair, names = some pair → pair.2.val < q.tree.nodes.val.length := by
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
          exact ⟨(reference read).toRetains.carry prior,by rintro _ h;cases h;exact (reference read).low⟩
      all_goals
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact ⟨prior,by simp⟩
  all_goals
    obtain ⟨has,_,run⟩ := returned run
    cases has
    case true =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,read,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨(reference read).toRetains.carry current,by rintro _ h;cases h;exact (reference read).low⟩
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨current,by simp⟩
    cases Result.ok_injective run
    exact ⟨current,by simp⟩

end Expr

end RustM4.ParserRoom.Extent
