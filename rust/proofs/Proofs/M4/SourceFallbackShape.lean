import Proofs.M4.Builder

/-! The parser reads the name after a dot as the lexical fallback of the
member access. Attached Grace markers wrap that read in one more
expression. Detached markers leave it bare, and their error is dropped
if the reader has already stopped. A returned fallback is therefore one
or two expressions, and the read has exactly the span that is returned
as the member's name. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel parser

namespace SourceFallbackShape

/-- A new expression goes last in the node table. Its address reads it
back, and every earlier address reads the same expression as before. -/
private theorem emitted {a b : raw.Tree} {form pos chain} {n : raw.Node}
    (call : raw.Tree.emit a form pos chain = .ok (n,b)) :
    b.nodes.val[n.val]? = some ⟨form,pos,pos,chain⟩ ∧
      ∀ {i : Nat} {e}, a.nodes.val[i]? = some e → b.nodes.val[i]? = some e := by
  unfold raw.Tree.emit raw.Tree.push_expr at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  simp only [Host.pushedAny push]
  refine ⟨by simp,fun old => ?_⟩
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1]

/-- The read of the name comes first. A wrapper is appended after it, so
the read stays at the address that the wrapper stores. -/
private theorem reference {p q : Parser} {token grace span attached} {k : raw.Node}
    (call : grammar.Parser.reference p token grace span attached = .ok (k,q)) :
    ∃ e, q.tree.nodes.val[k.val]? = some e ∧
      (e.form = .Resolve token.span ∨
        ∃ j flags x, e.form = .Grace j flags ∧ q.tree.nodes.val[j.val]? = some x ∧
          x.form = .Resolve token.span) := by
  unfold grammar.Parser.reference at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨inner,_⟩ := emitted make
  cases attached
  case' false => obtain ⟨_,_,call⟩ := returned call
  case' true =>
    simp only [↓reduceIte] at call
    split at call
    case' isFalse => split at call
  all_goals
    first
    | (cases Result.ok_injective call
       exact ⟨_,inner,.inl rfl⟩)
    | (obtain ⟨⟨_,_⟩,wrap,call⟩ := returned call
       obtain ⟨outer,kept⟩ := emitted wrap
       cases Result.ok_injective call
       exact ⟨_,outer,.inr ⟨_,_,_,rfl,kept inner,rfl⟩⟩)

/-- A returned name was read by `reference` from the token whose span is
returned with it. A refused marker, a missing name and a recovery return
no name. -/
private theorem named {p q : Parser} {dot : lexer.Token} {field : source.Span} {k : raw.Node}
    (call : grammar.Parser.dot_name p dot = .ok (some (field,k),q)) :
    ∃ r token grace span attached, token.span = field ∧
      grammar.Parser.reference r token grace span attached = .ok (k,q) := by
  unfold grammar.Parser.dot_name at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨tilde,_,call⟩ := returned call
  cases tilde
  case' true =>
    obtain ⟨touching,_,call⟩ := returned call
    cases touching
    case true =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨has,_,call⟩ := returned call
      cases has
      case' true =>
        obtain ⟨same,_,call⟩ := returned call
        cases same
        case true =>
          obtain ⟨_,_,call⟩ := returned call
          obtain ⟨⟨_,_⟩,_,call⟩ := returned call
          obtain ⟨_,_,call⟩ := returned call
          obtain ⟨⟨_,_⟩,read,call⟩ := returned call
          cases Result.ok_injective call
          exact ⟨_,_,_,_,_,rfl,read⟩
      all_goals
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        cases Result.ok_injective call
  all_goals
    obtain ⟨has,_,call⟩ := returned call
    cases has
    case true =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,read,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨_,_,_,_,_,rfl,read⟩
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
    cases Result.ok_injective call

end SourceFallbackShape

/-- A fallback returned by `dot_name` either reads exactly the span
returned with it or is one Grace expression around that read. Only the
return is used. The parser may have stopped or reported errors, before
this step or in it, and its tree may be malformed. -/
theorem source_fallback_shape {p q : Parser} {dot : lexer.Token} {field : source.Span}
    {k : raw.Node} (call : grammar.Parser.dot_name p dot = .ok (some (field,k),q)) :
    ∃ e, q.tree.nodes.val[k.val]? = some e ∧
      (e.form = .Resolve field ∨
        ∃ j flags x, e.form = .Grace j flags ∧ q.tree.nodes.val[j.val]? = some x ∧
          x.form = .Resolve field) := by
  obtain ⟨_,_,_,_,_,rfl,read⟩ := SourceFallbackShape.named call
  exact SourceFallbackShape.reference read

end RustM4.Clauses
