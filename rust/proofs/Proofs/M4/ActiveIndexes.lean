import Proofs.M4.RankedScope
import Proofs.M4.InitialLookup
import Proofs.M4.MemberKeys
import Proofs.M4.FirstExclusions
import Proofs.M4.SettledTables
import Proofs.M4.RootedLookup

/-! All lookup questions on a rewritten program. An answer must be
proved for every allowed spelling and both chain modes, independently
of what the source itself asked. Separate the remaining index updates
from the table, member and scan bounds already supplied by the trace. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

structure IndexUpdates (a : Analysis) : Prop where
  summaries : Lookup.Enumerated a.facts a.scopes
  candidates : Aligned a.facts.candidates
  absent : Aligned a.facts.absent
  offered : Aligned a.facts.offered
  branches : Aligned a.facts.branch_names
  providers : ∀ n : graph.Name, n.val < a.program.names.words.val.length →
    Lookup.OpenTables a.program a.scopes a.facts n

def InitialEvidence (l : Loaded) : Prop :=
  ∀ s, scope.build l.program l.prelude l.root = .ok s → FirstLookup l s

theorem indexed_start {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (image : Acquired t d profile ops inputs l)
    (done : a.rewrites.complete = true)
    (evidence : InitialEvidence l) (facts : IndexUpdates a) : LookupAt l a := by
  obtain ⟨_,_,_,_,root,_,get,take,_,_,_,rewrites,_,_,built,_,_,ready⟩ :=
    Applied.receipt call within
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans run)
  rw [(ready (by rwa [←rewrites])).2] at built
  have first := evidence _ built
  obtain ⟨_,room,names,members,props,aligned,excluded,_,rank⟩ :=
    ranked_submission call within read run done built first.owners first.tables
  have indexed := Lookup.indexed_origins first.owners
  refine ⟨?_,_,built,first.directory,first.owners,first.queries⟩
  have tables : Lookup.TablesAt a.program a.scopes a.facts :=
    ⟨aligned,
      by
        intro i n m entry
        rw [props] at entry
        rw [members]
        exact indexed i n m entry,
      facts.summaries,excluded (Enrollment.first_exclusions built).2,
      facts.candidates,facts.absent,facts.offered⟩
  have words : 0 < a.program.names.words.val.length := by
    obtain ⟨_,atName,_⟩ := Option.map_eq_some_iff.mp (Idle.acquired_catalogue image).1
    rw [names]
    exact Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.mp atName).choose
  exact Lookup.from_tables (Applied.settled call within done).1 tables facts.branches rank room
    words facts.providers

theorem active_lookup {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (image : Acquired t d profile ops inputs l)
    (checks : EntryChecks l policy inputs) (done : a.rewrites.complete = true)
    (space : ScopeRoom l inputs) (facts : IndexUpdates a) : LookupAt l a :=
  indexed_start read within run call image done
    (fun _ built => first_lookup read fit run image checks space built) facts

theorem lookup_from_indices
    (examples : LookupWitnesses) (total : Total) (fetched : Fetched)
    (remaining : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ¬Loading.Over t inputs → ∀ d l a, parser.parse t cap profile = .ok d → d.root ≠ none →
        katlang_kernel.acquire t d profile ops policy inputs = .ok l →
        with_modules t cap profile ops policy inputs = .ok a →
        Acquired t d profile ops inputs l → EntryChecks l policy inputs →
        a.rewrites.complete = true → ScopeRoom l inputs ∧ IndexUpdates a) :
    Completion.SourceLookup := by
  refine source_lookup.mpr ⟨examples,total,fetched,?_⟩
  intro t cap profile ops policy inputs fit within d l a read root run call image checks active
  have bounds := remaining _ _ _ _ _ _ fit within d l a read root run call image checks active
  exact active_lookup read fit within run call image checks active bounds.1 bounds.2

end RustM4.Configured
