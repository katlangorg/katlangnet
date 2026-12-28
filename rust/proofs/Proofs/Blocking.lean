import Proofs.Notices
import Relations.Embedding
import Proofs.M4.Projected

/-! Raw syntax blocks execution even when the only error is dropped.
The M4 barrier additionally permits analysis of a recovered tree. -/

namespace RustM3

open Aeneas.Std katlang_kernel RustM2

set_option maxHeartbeats 2400000 in
theorem refusal_exact (d : raw.Document) :
    elaboration.refusal d = .ok (refusal d) := by
  cases dropped : d.diagnostics.dropped with
  | some _ =>
    simp [refusal,elaboration.refusal,dropped,core.option.Option.is_none]
  | none =>
    cases kept : d.diagnostics.prefix.val with
    | nil =>
      simp [refusal,elaboration.refusal,dropped,kept,core.option.Option.is_none]
    | cons hd tail =>
      cases tail with
      | cons =>
        simp [refusal,elaboration.refusal,dropped,kept,core.option.Option.is_none]
      | nil =>
        rcases hd with ⟨issue,_|s,sev⟩
        · simp [refusal,elaboration.refusal,dropped,kept,core.option.Option.is_none,eqval,readAt]
        simp [refusal,elaboration.refusal,dropped,kept,core.option.Option.is_none,eqval,readAt]
        cases issue with
        | SourceLength | Lexical => simp
        | Syntax p =>
          cases p <;> simp
          rename_i k
          cases k <;> simp

theorem barred (d : raw.Document) (errors : 0 < d.diagnostics.errors.val) :
    diagnostics.Notices.blocked d.diagnostics = .ok true ∧
    elaboration.refusal d = .ok (refusal d) := by
  exact ⟨by simp [diagnostics.Notices.blocked,bne_iff_ne,Nat.ne_of_gt errors],
    refusal_exact d⟩

theorem no_execution (t : Text) (d : raw.Document)
    (parse : parser.parse t lexer.MAX_NOTICES .Native = .ok d)
    (errors : 0 < d.diagnostics.errors.val) :
    ∃ r, Projected t (.Ok r) ∧ Refusal (refusal d) r :=
  ⟨_,.diagnosed parse errors (refusal_exact d),rfl,rfl,rfl,new_val _⟩

theorem omitted (t : Text) (d : raw.Document)
    (parse : parser.parse t lexer.MAX_NOTICES .Native = .ok d)
    (history : List diagnostics.Diagnostic) (h : Retains d.diagnostics history 1000)
    (dropped : (history.drop 1000).any errorBit = true) :
    ∃ r, Projected t (.Ok r) ∧ Refusal (.Source d) r := by
  have has : history.any errorBit = true := by
    conv => lhs; arg 1; rw [←List.take_append_drop 1000 history]
    rw [List.any_append,dropped,Bool.or_true]
  have errors : 0 < d.diagnostics.errors.val := by
    have := blocking d.diagnostics h
    simp [diagnostics.Notices.blocked,has,bne_iff_ne,eqval] at this
    omega
  have notEmpty : (history.drop 1000).isEmpty = false := by
    cases eq : history.drop 1000 <;> simp_all
  have exactIssue : refusal d = .Source d := by
    simp [refusal,h.missing,marker,notEmpty,dropped]
  exact exactIssue ▸ no_execution t d parse errors

end RustM3
