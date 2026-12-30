import Proofs.M4.DeclaredTable
import Proofs.M4.PostedLookup
import Proofs.M4.MemberSource

/-! No caller premise on the declaring vectors. The actual loader
preserves the distinct positions, the scope trace schedules each
body once, and the census includes every visible declaration. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage Lookup

structure SavedAnswers (a : Analysis) : Prop where
  current : ∀ (i : graph.Instance) summary, a.facts.summaries.val[i.val]? = some summary →
    ∀ k, Entry a.facts.offers.provided i k () → k ∈ keys summary
  cached : ∀ n : graph.Name, n.val < a.program.names.words.val.length →
    ∀ i r, Entry a.facts.offers.answers i n r → Tier a.program a.scopes a.facts i n r

theorem declared_start {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (active : a.rewrites.complete = true)
    (evidence : InitialEvidence l) (saved : SavedAnswers a) : ProviderEvidence a := by
  obtain ⟨_,_,s,_,_,build,start,extend,_,kept⟩ := active_scan read within run call active
  have first := evidence _ build
  obtain ⟨_,_,names,members,properties,_⟩ :=
    ranked_submission call within read run active build first.owners first.tables
  have slots : Census.DistinctSlots l.program (Census.owners l.prelude s) :=
    fun i _ => PropertyOwners.distinct_slots run i
  refine ⟨saved.current,?_,saved.cached⟩
  intro n low i summary get
  obtain ⟨v,atV,once,all⟩ := kept.declarations (a := a) (n := n) first.owners first.tables.properties
    slots start extend names members properties low
  exact ⟨v,atV,once,fun k _ => all k⟩

theorem active_declarations {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (image : Acquired t d profile ops inputs l)
    (checks : EntryChecks l policy inputs) (active : a.rewrites.complete = true)
    (room : ScopeRoom l inputs) (saved : SavedAnswers a) : ProviderEvidence a :=
  declared_start read within run call active
    (fun _ built => first_lookup read fit run image checks room built) saved

theorem lookup_after_declarations
    (examples : LookupWitnesses) (total : Total) (fetched : Fetched)
    (remaining : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ¬Loading.Over t inputs → ∀ d l a, parser.parse t cap profile = .ok d → d.root ≠ none →
        katlang_kernel.acquire t d profile ops policy inputs = .ok l →
        with_modules t cap profile ops policy inputs = .ok a →
        Acquired t d profile ops inputs l → EntryChecks l policy inputs →
        a.rewrites.complete = true → ScopeRoom l inputs ∧ SavedAnswers a) :
    Completion.SourceLookup := by
  apply lookup_after_scans examples total fetched
  intro t cap profile ops policy inputs fit within d l a read root run call image checks active
  have bounds := remaining _ _ _ _ _ _ fit within d l a read root run call image checks active
  exact ⟨bounds.1,active_declarations read fit within run call image checks active bounds.1 bounds.2⟩

end RustM4.Configured
