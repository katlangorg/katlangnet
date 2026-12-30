import Proofs.M4.ActiveIndexes
import Proofs.M4.SolverKeys

/-! Connect the settlement census to the original lookup quantifier.
No assumption on summary coverage or on physical alignment of the
candidate, absence, offer, branch or answer tables is needed here. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage Lookup

theorem starting_facts {l a old root}
    (call : katlang_kernel.begin l = .ok (a,old,root)) :
    «structure».Facts.empty l.prelude = .ok a.facts := by
  rw [katlang_kernel.begin] at call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,fresh,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact fresh

theorem active_keys {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (done : a.rewrites.complete = true) : Census.Keys a.facts l.program.bodies.val.length := by
  obtain ⟨_,_,_,_,_,_,get,take,entry,_,_,rewrites,facts,_,_,graph,_,ready⟩ :=
    Applied.receipt call within
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans run)
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := (ready (by rwa [←rewrites])).1.stages
  have indexed := Census.settled (starting_facts entry) settle
  rw [graph] at indexed
  rwa [facts]

def Providers (a : Analysis) : Prop :=
  ∀ n : graph.Name, n.val < a.program.names.words.val.length →
    Lookup.OpenIndex a.program a.scopes a.facts n

theorem keys_start {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (done : a.rewrites.complete = true)
    (evidence : InitialEvidence l) (providers : Providers a) : IndexUpdates a := by
  have keys := active_keys read within run call done
  obtain ⟨_,_,_,_,_,_,get,take,_,_,_,rewrites,_,_,built,_,_,ready⟩ :=
    Applied.receipt call within
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans run)
  rw [(ready (by rwa [←rewrites])).2] at built
  have first := evidence _ built
  have size := (ranked_submission call within read run done built first.owners first.tables).1
  refine ⟨?_,keys.candidates,keys.absent,keys.offered,keys.branches,
    fun n lt => ⟨providers n lt,keys.provided,keys.answers⟩⟩
  intro i l get
  have valid := (List.getElem?_eq_some_iff.mp get).choose
  rw [size,←keys.size] at valid
  exact ⟨_,List.getElem?_eq_getElem valid⟩

theorem active_indices {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (image : Acquired t d profile ops inputs l)
    (checks : EntryChecks l policy inputs) (done : a.rewrites.complete = true)
    (space : ScopeRoom l inputs) (providers : Providers a) : IndexUpdates a :=
  keys_start read within run call done
    (fun _ built => first_lookup read fit run image checks space built) providers

theorem lookup_from_providers
    (examples : LookupWitnesses) (total : Total) (fetched : Fetched)
    (remaining : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ¬Loading.Over t inputs → ∀ d l a, parser.parse t cap profile = .ok d → d.root ≠ none →
        katlang_kernel.acquire t d profile ops policy inputs = .ok l →
        with_modules t cap profile ops policy inputs = .ok a →
        Acquired t d profile ops inputs l → EntryChecks l policy inputs →
        a.rewrites.complete = true → ScopeRoom l inputs ∧ Providers a) :
    Completion.SourceLookup := by
  apply lookup_from_indices examples total fetched
  intro t cap profile ops policy inputs fit within d l a read root run call image checks active
  have bounds := remaining _ _ _ _ _ _ fit within d l a read root run call image checks active
  exact ⟨bounds.1,active_indices read fit within run call image checks active bounds.1 bounds.2⟩

end RustM4.Configured
