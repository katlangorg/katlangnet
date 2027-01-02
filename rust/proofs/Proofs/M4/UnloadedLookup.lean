import Proofs.M4.UnloadedInitial
import Proofs.M4.PassedEntry
import Proofs.M4.LookupStart

/-! On every history without a successful module import,
including pending clauses, the only structural conditions for
initial lookup are the pattern forest and the narrow-platform
row bound. A successful splice has its own traversal proof. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

theorem initial_from_load {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops inputs)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (image : Acquired t d profile ops inputs l)
    (active : a.rewrites.complete = true)
    (space : LoadSpace l inputs) : InitialEvidence l := by
  rcases space with ⟨stable,shape⟩ | permits
  · exact Unloaded.initial read fit run image stable (passed_entry read within run call active).1 shape
  intro s built
  have safe := image.traversable read ParserRoom.Meter.parser_storage fit permits
  obtain ⟨dir,owners,tables,size,_,rank⟩ := built_table safe built
  exact ⟨tables,dir,owners,fun _ inj mode i bound n =>
    resolved tables.binders tables.promotions tables.properties inj rank mode i (by rwa [size]) n⟩

theorem lookup_from_load
    (examples : LookupWitnesses) (total : Total) (fetched : Fetched)
    (remaining : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ¬Loading.Over t inputs → ∀ d l a, parser.parse t cap profile = .ok d → d.root ≠ none →
        katlang_kernel.acquire t d profile ops policy inputs = .ok l →
        with_modules t cap profile ops policy inputs = .ok a →
        Acquired t d profile ops inputs l → EntryChecks l policy inputs →
        a.rewrites.complete = true → LoadSpace l inputs ∧ SavedAnswers a) :
    Completion.SourceLookup := by
  refine source_lookup.mpr ⟨examples,total,fetched,?_⟩
  intro t cap profile ops policy inputs fit within d l a read root run call image checks active
  have bounds := remaining _ _ _ _ _ _ fit within d l a read root run call image checks active
  exact lookup_start read within run call image active
    (initial_from_load read fit within run call image active bounds.1) bounds.2

end RustM4.Configured
