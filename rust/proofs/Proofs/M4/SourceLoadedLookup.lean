import Proofs.M4.SourceLoadedStart
import Proofs.M4.EntryProof

/-! Initial lookup after real imports. The inspection itself may mark
a pending branch, but the property index, originals and ranked answers
refer to the same table as before that inspection. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage Configured Ownership

theorem OneDocument.fetched (one : OneDocument) (live : LiveDeclarations) : Fetched := by
  intro t cap profile ops policy table fit legal d l a read _ clean run _
  obtain ⟨_,again,image⟩ := one.acquire live fit legal read clean policy
  cases Result.ok_injective (again.symm.trans run)
  exact image

def ProviderAnswers : Prop :=
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
    ∀ d l a, parser.parse t cap profile = .ok d → d.root ≠ none →
      katlang_kernel.acquire t d profile ops policy inputs = .ok l →
      with_modules t cap profile ops policy inputs = .ok a →
      Acquired t d profile ops inputs l → Entered l policy →
      a.rewrites.complete = true → InitialEvidence l → SavedAnswers a

theorem lookup (examples : LookupWitnesses) (total : Total)
    (data : Expansion.Documents) (live : LiveDeclarations)
    (providers : ProviderAnswers) : Completion.SourceLookup := by
  have one := data.single
  refine source_lookup.mpr ⟨examples,total,one.fetched live,?_⟩
  intro t cap profile ops policy inputs fit legal d l a read root run call image _ active
  have enter := passed_entry read legal run call active
  have initial := one.first_lookup live fit legal read root run image enter.1
  exact lookup_start read legal run call image active initial
    (providers _ _ _ _ _ _ fit legal _ _ _ read root run call image enter active initial)

end RustM4.SourceAdmission.SourceBranches
