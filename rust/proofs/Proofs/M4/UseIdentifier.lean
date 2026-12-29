import Proofs.M4.UseSpelling

/-! Distinguish a missing spelling, where the old register can still
be returned, from a usable extension alongside an ordinary receiver. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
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

theorem Term.input (h : Term p xs n) (r) : Term {p with input := r} xs n :=
  ⟨h.stack,h.typed,h.safe,h.value⟩

def Member (q : Parser) (xs : List Action) (n : raw.Node) :
    Option (source.Span × raw.Node) → Prop
  | none => Carry q.tree q.stack q.result
  | some (_,fb) => Term q xs n ∧ Space.node ⟨q.tree,xs,[]⟩ fb

theorem dot_name {t names} (run : grammar.Parser.dot_name p t = .ok (names,q))
    (current : Carry p.tree p.stack p.result) (term : Term p xs n) : Member q xs n names := by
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
      have recv := (tildes marks).term (term.input _)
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
          exact (reference read).term (recv.input _)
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
      exact (reference read).term (term.input _)
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact current
    cases Result.ok_injective run
    exact current

end RustM4.ParserRoom.Uses.Expr
