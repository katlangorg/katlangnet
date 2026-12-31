import Proofs.M4.SourcePostfixInputs

/-! A declaration after the dot leaves the old receiver in place.
A named member either starts an argument list or finishes the call
immediately. A spread receiver uses the fallback as its callee. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel parser

theorem dot_paths {p q : Parser} {n : raw.Node} {dot : lexer.Token}
    (call : expression.Parser.dot p n dot = .ok q) :
    (∃ r, q = {p with input := r}) ∨
    grammar.Parser.dot_name p dot = .ok (none,q) ∨
    ∃ field k u supply,
      grammar.Parser.dot_name p dot = .ok (some (field,k),u) ∧
      (supply = expression.Supply.Member n field k dot.span ∨
        supply = expression.Supply.SpreadReceiver n k dot.span) ∧
      (expression.Parser.arguments u supply = .ok q ∨
        expression.Parser.complete_call u supply none dot.span = .ok q) := by
  rw [expression.Parser.dot] at call
  obtain ⟨same,_,call⟩ := returned call
  cases same
  case' true =>
    obtain ⟨leads,_,call⟩ := returned call
    cases leads
    case' true =>
      obtain ⟨decl,_,call⟩ := returned call
      cases decl
      case true =>
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        cases Result.ok_injective call
        exact .inl ⟨_,rfl⟩
  case' false =>
    obtain ⟨decl,_,call⟩ := returned call
    cases decl
    case true =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact .inl ⟨_,rfl⟩
  all_goals
    right
    obtain ⟨⟨o,u⟩,named,call⟩ := returned call
    rcases o with _|⟨field,k⟩
    · cases Result.ok_injective call; exact .inl named
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨supply,route,call⟩ := returned call
    refine .inr ⟨field,k,u,supply,named,?_,?_⟩
    · split at route <;> cases Result.ok_injective route
      · exact .inr rfl
      exact .inl rfl
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · exact .inl call
    exact .inr call

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
