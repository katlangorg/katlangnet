import KatLangArityLaws.WrittenDeclarationLaws
import Proofs.M4.CorePlaces

/-! The one declaration rule finds no difference between a declaration and
itself. So a tree in which each declaration identity names one occurrence
passes that rule. -/

namespace RustM4.CoreTree

open KatLang

theorem identity_self (a : PropertyIdentity) : (a == a) = true := by
  cases a <;> simp [BEq.beq,instBEqPropertyIdentity.beq]

theorem identity_eq {a b : PropertyIdentity} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> simp_all [BEq.beq,instBEqPropertyIdentity.beq]

theorem scope_self : (s : ScopeCtx) → sameDeclaringScope s s = true
  | .mk p ps op pr out bs act id => by
    cases id with
    | none => cases p <;> simp [sameDeclaringScope]
    | some a =>
      cases p with
      | none => simp [sameDeclaringScope,identity_self]
      | some s => simp [sameDeclaringScope,identity_self,scope_self s]

theorem wiring_self (a : Algorithm) : sameBlockWiring a a = true := by
  rw [sameBlockWiring]
  cases a.parent <;> simp [scope_self]

theorem wired_self (xs : List Algorithm) : blocksWiredAlike xs xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [blocksWiredAlike,wiring_self,ih]

theorem target_self (e : Expr) : aliasTargetsAgree e e = true :=
  WrittenTargetView.agree_refl e

theorem expr_self (e : Expr) : writtenExprsAgree e e = true := by
  simp [writtenExprsAgree,target_self,wired_self]

theorem exprs_self (es : List Expr) : writtenExprListsAgree es es = true := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [writtenExprListsAgree,expr_self,ih]

theorem member_self (p : PropDef) : declarationMembersAgree p p = true := by
  simp [declarationMembersAgree,aliasMembersAgree,target_self,wiring_self]

theorem members_self (ps : List PropDef) : declarationMemberListsAgree ps ps = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [declarationMemberListsAgree,member_self,ih]

theorem branches_self (bs : List CondBranch) : declarationBranchesAgree bs bs = true := by
  have one : branchListsAgree bs bs = true := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [branchListsAgree,target_self,WrittenDeclarationLaws.clausePatternsAgree_iff,ih]
  simp [declarationBranchesAgree,one,wired_self]

theorem body_self (a : Algorithm) : declarationBodyDifference? a a = none := by
  cases a <;> simp [declarationBodyDifference?,exprs_self,branches_self,
    WrittenDeclarationLaws.parameterPatternListsAgree_iff]

theorem difference_self (o : DeclarationOccurrence) : declarationDifference? o o = none := by
  obtain ⟨id,al,os,ps⟩ := o
  rw [declarationDifference?]
  cases al with
  | none => simp [members_self,exprs_self]
  | some a => cases a <;> simp [members_self,exprs_self,expr_self,body_self]

/-- One occurrence for each identity. -/
def Single (xs : List DeclarationOccurrence) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ i, a.identity? = some i → b.identity? = some i → a = b

theorem no_differences {xs : List DeclarationOccurrence} (one : Single xs) :
    declarationDifferencesIn xs = [] := by
  suffices h : ∀ (ys : List DeclarationOccurrence) (refs : List (PropertyIdentity × DeclarationOccurrence)),
      (∀ y ∈ ys, y ∈ xs) → (∀ r ∈ refs, r.2 ∈ xs ∧ r.2.identity? = some r.1) →
        declarationDifferencesIn.go refs ys = [] from
    h xs [] (fun _ mem => mem) (by simp)
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons b ys ih =>
    intro refs sub held
    have later : ∀ y ∈ ys, y ∈ xs := fun y mem => sub y (List.mem_cons_of_mem _ mem)
    rw [declarationDifferencesIn.go]
    cases id : b.identity? with
    | none => exact ih refs later held
    | some i =>
      simp only
      cases hit : refs.find? (fun r => r.1 == i) with
      | none =>
        refine ih _ later fun r mem => ?_
        rcases List.mem_cons.mp mem with rfl|mem
        · exact ⟨sub b List.mem_cons_self,id⟩
        · exact held r mem
      | some r =>
        obtain ⟨j,a⟩ := r
        obtain ⟨there,known⟩ := held _ (List.mem_of_find?_eq_some hit)
        have same : j = i := identity_eq
          (List.find?_some (p := fun r : PropertyIdentity × DeclarationOccurrence => r.1 == i) hit)
        cases same
        cases one a there b (sub b List.mem_cons_self) i known id
        have keep : (b.algorithm.isNone && b.algorithm.isSome) = false := by
          cases b.algorithm <;> rfl
        simp only [keep,difference_self]
        exact ih refs later held

theorem declared_ok {e : Expr} (one : Single (occurs (.expr e))) :
    declarationViolation? e = none := by
  have none' : declarationDifferences e = [] := no_differences one
  rw [declarationViolation?,declarationConflict?,none']
  rfl

end RustM4.CoreTree
