import Relations.Clauses

/-! Classification and whole-group construction against the live core definition. -/

namespace RustM3.Clauses

open Aeneas.Std katlang_kernel RustM2

open KatLang (Algorithm)

variable {i : Input} {ps : List Syntax.Pattern} {qs : List KatLang.Pattern}

theorem patterns (h : Matches i ps qs) :
    allEligible ps = (KatLang.Pattern.parameterPatternsOf? qs).isSome := by
  induction h <;> simp only [allEligible,eligible,KatLang.Pattern.parameterPatternsOf?,
    KatLang.Pattern.parameterPattern?,Bool.false_and,Bool.true_and]
  all_goals first | rfl | simp_all
  case fixed => rename_i ys _ _ _; cases KatLang.Pattern.parameterPatternsOf? ys <;> rfl
  case collect => rename_i ys _ _ _; cases KatLang.Pattern.parameterPatternsOf? ys <;> rfl
  all_goals
    rename_i bs _ ys _ _ _ _
    cases KatLang.Pattern.parameterPatternsOf? bs <;>
      cases KatLang.Pattern.parameterPatternsOf? ys <;> rfl

theorem packed (qs : List KatLang.Pattern) :
    KatLang.Pattern.plainClauseParameterPatterns? (head qs) =
      KatLang.Pattern.parameterPatternsOf? qs := by
  match qs with
  | [] => rfl
  | [q] => cases q <;> rfl
  | q::_::_ => cases q <;> rfl

theorem single {lower a h b}
    (obs : Branch i lower (.mk h a) b) :
    Produces (kind [.mk h a]) [b] (Algorithm.elaborateClauseGroup [b]) := by
  obtain ⟨_,_,qs,items,pack⟩ := obs
  have E := (patterns items).trans (congrArg Option.isSome (packed qs).symm)
  rw [← pack] at E
  cases v : KatLang.Pattern.plainClauseParameterPatterns? b.pattern with
  | none =>
    simp [kind,E,v,Algorithm.elaborateClauseGroup,Algorithm.clauseGroupDefinitionKind]
    exact .conditional [b]
  | some xs =>
    simp [kind,E,v,Algorithm.elaborateClauseGroup,Algorithm.clauseGroupDefinitionKind]
    exact .ordinary v

theorem authority {lower arms bs} (obs : List.Forall₂ (Branch i lower) arms bs) :
    Produces (kind arms) bs (Algorithm.elaborateClauseGroup bs) := by
  cases obs with
  | nil => exact .conditional []
  | @cons a b xs ys h hs =>
    cases hs with
    | nil => cases a; exact single h
    | cons => cases a; exact .conditional _

end RustM3.Clauses
