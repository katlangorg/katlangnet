import Proofs.M4.ActiveKeys
import Proofs.M4.BlankOffers
import Proofs.M4.OfferTable

/-! No caller supplies a list of providers. Recover the actual first
census, transport the declaration vectors unchanged, and derive
uniqueness and index membership for every returned list. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership «structure»

theorem Blank.offers {f : Facts} (h : Blank f) : Listed f := by
  intro i a get
  simp [h.listed i a get]

theorem first_scan {g s f l m t u k v p}
    (start : Facts.empty p = .ok f)
    (call : «structure».settle g s f l m = .ok (t,u,k,v)) :
    Listed u ∧ Published g u ∧
      ∃ original, Facts.extend f g s = .ok original ∧ Blank original ∧ Retained original u := by
  obtain ⟨original,grow,record⟩ := tracked start call
  have cold := initial_offers start grow
  have h := record.prior
  exact ⟨h.listed cold.offers,(published start grow).keep h.offered,
    original,grow,cold,h⟩

end RustM4.Lookup.Census

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage Lookup

theorem active_scan {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (done : a.rewrites.complete = true) :
    Census.Listed a.facts ∧ Published l.program a.facts ∧
    ∃ s f original, scope.build l.program l.prelude l.root = .ok s ∧
      «structure».Facts.empty l.prelude = .ok f ∧
      «structure».Facts.extend f l.program s = .ok original ∧
      Census.Blank original ∧ Census.Retained original a.facts := by
  obtain ⟨_,_,_,_,_,_,get,take,entry,_,_,rewrites,facts,_,build,graph,_,ready⟩ :=
    Applied.receipt call within
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans run)
  obtain ⟨⟨_,_,_,trace,_⟩,rfl⟩ := ready (by rwa [←rewrites])
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := trace.stages
  have start := starting_facts entry
  rw [graph] at settle
  obtain ⟨listed,table,_,grow,blank,fields⟩ := Census.first_scan start settle
  rw [facts]
  exact ⟨listed,table,_,_,_,build,start,grow,blank,fields⟩

end RustM4.Configured
