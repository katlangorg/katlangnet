import Proofs.M4.SourceLoadedStart

/-! Initial lookup after real imports. The inspection itself may mark
a pending branch, but the property index, originals and ranked answers
refer to the same table as before that inspection. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage Configured Ownership

theorem OneDocument.first_lookup (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops policy inputs d l} (fit : CallerTables.Fits ops inputs)
    (legal : ¬Loading.Over t inputs)
    (read : parser.parse t cap profile = .ok d) (root : d.root ≠ none)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (clear : Absent.initialFailure l.program policy = none) : InitialEvidence l := by
  by_cases localOnly : Unloaded.Local l inputs
  · exact Unloaded.initial_local read fit run image localOnly clear
  cases inputs with
  | none => exact (localOnly (.inl rfl)).elim
  | some table =>
    have used := fun h => localOnly (.inr h)
    obtain ⟨_,room⟩ := (one.imported live fit legal read run used).2 policy clear
    obtain ⟨_,_,outer⟩ := image.outer read ParserRoom.Meter.parser_storage fit
    obtain ⟨i,get⟩ := Option.ne_none_iff_exists'.mp root
    have entry : l.root = some i := by
      obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
      exact same.trans get
    obtain ⟨_,_,a,hit⟩ := image.position read entry
    obtain ⟨_,before,_,_,_,after⟩ := room.before_inspection outer hit
    intro s built
    rw [entry,before] at built
    obtain ⟨tabs,dir,origins,answers⟩ := after s built
    exact ⟨tabs,dir,by rw [entry]; exact origins,answers⟩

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
