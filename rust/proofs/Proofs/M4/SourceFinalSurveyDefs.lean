import Proofs.M4.RootedSignatures

/-! Query and survey obligations on the production graph of a rooted
resolution. Each conjunction uses a single table of role inputs. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel

def FromRoot (P : Analysis → Prop) : Prop :=
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
  ∀ d l a first original root staged,
    parser.parse t cap profile = .ok d → d.root ≠ none →
    acquire t d profile ops policy inputs = .ok l →
    with_modules t cap profile ops policy inputs = .ok a →
    EntryChecks l policy inputs →
    katlang_kernel.begin l = .ok (first,original,root) →
    resolve first root = .ok staged → a.selection = staged.selection →
    Applied.Reported first root staged → root = l.root →
    staged.rewrites.complete = true → P staged

def Queries (b : Analysis) : Prop :=
  ∀ spell : Ownership.Spell, Function.Injective spell → ∃ m,
    Roles.Queries b.selection b.program ⟨b.scopes,b.facts,b.map⟩ spell m

def Eager (b : Analysis) : Prop :=
  ∀ spell : Ownership.Spell, Function.Injective spell → ∃ m,
    Roles.Queries b.selection b.program ⟨b.scopes,b.facts,b.map⟩ spell m ∧
    Completion.Survey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ m

def Both (b : Analysis) : Prop :=
  ∀ spell : Ownership.Spell, Function.Injective spell → ∃ m,
    Roles.Queries b.selection b.program ⟨b.scopes,b.facts,b.map⟩ spell m ∧
    Completion.Survey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ m ∧
    Completion.WrittenSurvey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ m

end RustM4.Configured.SourceFinalSurvey
