import Proofs.M4.ScopeLayout
import Proofs.M4.DeclaredLookup

/-! The static shape check is used only on the no-table route
after both entry checks. When resources are supplied the original
traversal requirement still covers the pending regions. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

def ScopeLayout (l : Loaded) : Option modules.source.Inputs → Prop
  | none => Absent.Separate l.program
  | some _ => AllowsTraversal l

theorem scope_room {t cap profile ops policy inputs d l}
    (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (checks : EntryChecks l policy inputs) (shape : ScopeLayout l inputs) :
    ScopeRoom l inputs := by
  cases inputs with
  | none => exact Absent.scope_space read fit run (checks rfl).1 shape
  | some _ => exact shape

theorem lookup_from_layout
    (examples : LookupWitnesses) (total : Total) (fetched : Fetched)
    (remaining : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ¬Loading.Over t inputs → ∀ d l a, parser.parse t cap profile = .ok d → d.root ≠ none →
        katlang_kernel.acquire t d profile ops policy inputs = .ok l →
        with_modules t cap profile ops policy inputs = .ok a →
        Acquired t d profile ops inputs l → EntryChecks l policy inputs →
        a.rewrites.complete = true → ScopeLayout l inputs ∧ SavedAnswers a) :
    Completion.SourceLookup := by
  apply lookup_after_declarations examples total fetched
  intro t cap profile ops policy inputs fit within d l a read root run call image checks active
  have bounds := remaining _ _ _ _ _ _ fit within d l a read root run call image checks active
  exact ⟨scope_room read fit run checks bounds.1,bounds.2⟩

end RustM4.Configured
