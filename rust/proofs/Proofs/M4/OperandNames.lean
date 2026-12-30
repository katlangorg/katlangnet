import Proofs.M4.OperandLaunch
import Proofs.M4.UseSpelling

/-! Grace wraps an allocated reference. A missing dot name can
leave the value register unchanged even when a diagnostic is added. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

theorem tildes {first x} (run : grammar.Parser.tildes p first = .ok (x,q)) (ok : Valid p) :
    Valid q := by
  obtain ⟨tree,stack,result⟩ := Uses.Expr.tildes run
  rwa [Valid,tree,stack,result]

theorem reject_grace (ok : Valid p) : Check (grammar.Parser.reject_grace p) := by
  intro q get
  rw [grammar.Parser.reject_grace] at get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨⟨_,_⟩,run,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  cases Result.ok_injective get
  have same := tildes run ok
  exact same

theorem reference {token grace span attached}
    (call : grammar.Parser.reference p token grace span attached = .ok (n,q))
    (ok : Valid p) : Valid q ∧ Inside q.tree n := by
  rw [grammar.Parser.reference] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨one,inner⟩ := emitted make (fun _ => trivial)
  cases attached
  case' false => obtain ⟨_,_,call⟩ := returned call
  case' true =>
    simp only [↓reduceIte] at call
    split at call
    case' isFalse => split at call
  all_goals
    first
    | (cases Result.ok_injective call
       exact ⟨ok.move one,inner⟩)
    | (obtain ⟨⟨_,_⟩,wrap,call⟩ := returned call
       cases Result.ok_injective call
       obtain ⟨two,result⟩ := emitted wrap (fun _ => inner)
       exact ⟨ok.move (one.trans two),result⟩)

theorem placeholder {span} (ok : Valid p) : Check (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder
  exact yield_node ok (by trivial)

theorem identifier (start : Valid p) : Check (grammar.Parser.name p) := by
  intro q run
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
    have prior := tildes marks start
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
      exact placeholder (by exact prior) _ run
  all_goals
    obtain ⟨⟨_,u⟩,marks,run⟩ := returned run
    obtain ⟨v,adjust,run⟩ := returned run
    have mid := tildes marks prior
    have ready : Valid v := by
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
      obtain ⟨ok,inside⟩ := reference read ready
      exact ok.store ⟨.refl _,inside⟩

theorem dot_name {t names} (run : grammar.Parser.dot_name p t = .ok (names,q))
    (current : Valid p) : Valid q ∧
      ∀ pair, names = some pair → Inside q.tree pair.2 := by
  rw [grammar.Parser.dot_name] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  case' true =>
    obtain ⟨attached,_,run⟩ := returned run
    cases attached
    case true =>
      obtain ⟨⟨_,_⟩,marks,run⟩ := returned run
      have prior := tildes marks current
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
          exact ⟨(reference read prior).1,by rintro _ h;cases h;exact (reference read prior).2⟩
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
      exact ⟨(reference read current).1,by rintro _ h;cases h;exact (reference read current).2⟩
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨current,by simp⟩
    cases Result.ok_injective run
    exact ⟨current,by simp⟩

end RustM4.ParserRoom.Operands
