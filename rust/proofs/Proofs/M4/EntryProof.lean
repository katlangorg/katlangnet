import Proofs.M4.UnloadedLookup
import Proofs.M4.ScheduledRoots

/-! The two source claims use the same acquisitions and the same
entry tests. Lookup only needs provider evidence for an actual
completed rewrite. Progress still includes every reported refusal. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

theorem total_from_load (start : ModuleStart) : Total ↔ ScheduledRoots := by
  rw [remaining,scheduled,table_progress,and_iff_right without_root,starts start]

theorem lookup_on_entry (examples : LookupWitnesses) (start : ModuleStart)
    (work : ScheduledRoots)
    (pending : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ¬Loading.Over t inputs → ∀ d l a, parser.parse t cap profile = .ok d → d.root ≠ none →
        katlang_kernel.acquire t d profile ops policy inputs = .ok l →
        with_modules t cap profile ops policy inputs = .ok a →
        Acquired t d profile ops inputs l → Edges l.program → Entered l policy →
        a.rewrites.complete = true → LoadSpace l inputs ∧ SavedAnswers a) :
    Completion.SourceLookup := by
  refine lookup_from_load examples ((total_from_load start).mpr work) start.fetched ?_
  intro t cap profile ops policy inputs fit within d l a read root run call image _ active
  have edges := (start.addresses read fit within root run).2
  exact pending _ _ _ _ _ _ fit within d l a read root run call image edges
    (passed_entry read within run call active) active

end RustM4.Configured
