import Proofs.M4.DottedAdmission
import Proofs.M4.HostCovered
import Proofs.M4.HostSmallFits

/-! A decision on the real submission path. Recover the structural
survey from the builder and the alleged limit, including on inputs
where well-formedness alone would not ensure admission. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel

theorem metered_answers : MeteredAnswers := by
  intro qs e room fits ids s g a stop calls record pack within unpaid run
  refine Allowance.cover_safe room fits calls record pack unpaid.1 ?_ run
  rcases within with cover|small
  · exact cover
  obtain ⟨stored,_,_⟩ :=
    Host.Storage.packed pack (Host.Storage.stored calls.built) (record.bounded.compact room).layout
  obtain ⟨_,_,invoked,_,names,keys,_,_,packed,either⟩ := submission_verdict qs e room
  cases (calls.unique invoked).2
  rcases either with ⟨_,malformed⟩|⟨_,_,_,_,phase⟩
  · cases Result.ok_injective (run.symm.trans malformed)
  rcases phase with ⟨_,_,deep,_⟩|⟨_,answer⟩
  · cases Result.ok_injective (run.symm.trans deep)
  have space := keys fits _ _ packed
  obtain ⟨_,_,table,here,_,_⟩ := answer.written space
  obtain ⟨_,result,_⟩ := answer.verdict names (.inr space)
  cases Result.ok_injective (run.symm.trans result)
  exact Small.fits small stored table here

theorem host_decision_bound : Completion.HostDecisionBound :=
  decisions.mpr ⟨dotted_family_admitted,metered_answers⟩

end RustM4.HostRules
