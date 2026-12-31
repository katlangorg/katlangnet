import Proofs.M4.SourceCompareChange

/-! Scheduling another operand, emitting the comparison, and refusing
an overlong chain all leave the declaration directory intact. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel parser

variable {p q : Parser}

private theorem operand_tables {n m issue}
    (call : expression.Parser.operand p n issue = .ok (m,q)) :
    q.declarations = p.declarations := by
  rw [expression.Parser.operand] at call
  obtain ⟨e,_,call⟩ := returned call
  cases h : e.form <;> rw [h] at call
  case Spread =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  all_goals cases Result.ok_injective call; rfl

theorem chained_tables {f n d pos}
    (call : expression.Parser.chained p f n d pos = .ok q) :
    q.declarations = p.declarations := by
  rw [expression.Parser.chained] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  obtain ⟨_,_,call⟩ := returned call
  rw [expression.Parser.yield_node] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

theorem compare_tables {first c prev op}
    (call : expression.Parser.comparison p first c prev op = .ok q) :
    q.declarations = p.declarations := by
  rw [expression.Parser.comparison.eq_def] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,d,_,_,_,_,_⟩,start,call⟩ := returned call
  have before : d = p.declarations := by
    cases c with
    | some => cases Result.ok_injective start; rfl
    | none =>
      obtain ⟨⟨_,_⟩,left,start⟩ := returned start
      obtain ⟨⟨_,_⟩,_,start⟩ := returned start
      obtain ⟨_,_,start⟩ := returned start
      cases Result.ok_injective start
      exact operand_tables left
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,u⟩,right,call⟩ := returned call
  have ready : u.declarations = p.declarations := (operand_tables right).trans before
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  case' isTrue =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,save,call⟩ := returned call
      rw [Parser.expression] at save call
      obtain ⟨_,_,save⟩ := returned save
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective save
      cases Result.ok_injective call
      exact ready
  all_goals exact (chained_tables call).trans ready

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
