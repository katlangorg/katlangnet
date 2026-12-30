import Proofs.M4.PostedSource

/-! What remains of the semantic open index after accounting for the
actual scans. A listed key is always posted. Conversely, an earlier
posting must still be a provider. The declaration vectors must cover
every visible offer, and every cached answer must still be valid. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage Lookup

structure ProviderEvidence (a : Analysis) : Prop where
  current : ∀ (i : graph.Instance) summary, a.facts.summaries.val[i.val]? = some summary →
    ∀ k, Entry a.facts.offers.provided i k () → k ∈ keys summary
  declarations : ∀ n : graph.Name, n.val < a.program.names.words.val.length →
    ∀ i : graph.Instance, ∀ summary, a.facts.summaries.val[i.val]? = some summary →
      ∃ v, a.facts.offers.declaring.val[n.val]? = some v ∧ v.val.Nodup ∧
        ∀ k ∈ keys summary, ∀ m, Shown a.program a.scopes a.facts k n (some m) → k ∈ v.val
  cached : ∀ n : graph.Name, n.val < a.program.names.words.val.length →
    ∀ i r, Entry a.facts.offers.answers i n r → Tier a.program a.scopes a.facts i n r

theorem ProviderEvidence.index {a : Analysis} (h : ProviderEvidence a)
    (listed : Census.Listed a.facts) : Providers a := by
  intro n low
  refine ⟨?_,h.cached n low⟩
  intro i summary get
  obtain ⟨v,read,distinct,includes⟩ := h.declarations n low i summary get
  obtain ⟨unique,posted⟩ := listed i summary get
  exact ⟨v,read,unique,distinct,fun k =>
    ⟨h.current i summary get k,posted k⟩,includes⟩

theorem lookup_after_scans
    (examples : LookupWitnesses) (total : Total) (fetched : Fetched)
    (remaining : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ¬Loading.Over t inputs → ∀ d l a, parser.parse t cap profile = .ok d → d.root ≠ none →
        katlang_kernel.acquire t d profile ops policy inputs = .ok l →
        with_modules t cap profile ops policy inputs = .ok a →
        Acquired t d profile ops inputs l → EntryChecks l policy inputs →
        a.rewrites.complete = true → ScopeRoom l inputs ∧ ProviderEvidence a) :
    Completion.SourceLookup := by
  apply lookup_from_providers examples total fetched
  intro t cap profile ops policy inputs fit within d l a read root run call image checks active
  have bounds := remaining _ _ _ _ _ _ fit within d l a read root run call image checks active
  exact ⟨bounds.1,bounds.2.index (active_scan read within run call active).1⟩

end RustM4.Configured
