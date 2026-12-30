import Proofs.M4.ImportSkipping
import Proofs.M4.FlagLocal

/-! The two entry outcomes after a skipped fetch. No successful
return from acquisition, preflight or scope construction is assumed.
A pending clause can still contribute its own region and sites. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported

variable {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
  {ops : Slice prelude.Operation} {table : modules.source.Inputs} {l : Loaded}

def EntryResult (l : Loaded) (policy : budget.Policy) :=
  (∃ z, complete l = .ok z ∧ RefusedAtEntry l policy z) ∨
    (Entered l policy ∧ ∃ a old, katlang_kernel.begin l = .ok (a,old,l.root) ∧
      FirstLookup l a.scopes ∧ a.scopes.inferred.entries.val = [])

theorem entry_result {policy inputs} (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l) (localOnly : Local l inputs) :
    EntryResult l policy := by
  have edges := (physical read fit run image localOnly).1
  rcases after_load read fit run image edges with live | stop
  · obtain ⟨_,a,old,_,_,get,_,answers,blank⟩ := local_entry read fit run image localOnly live
    exact .inr ⟨live,a,old,get,answers,blank⟩
  exact .inl stop

private theorem no_sources {inputs} (image : Acquired t d profile ops inputs l)
    (empty : l.modules.requests.val = []) : Local l inputs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,requests,_⟩ := image
  have size := requests.length_le
  rw [empty,List.length_nil,List.length_map] at size
  have noneAt := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
  right
  intro u s seen
  simp [Recorded,noneAt] at seen

theorem quiet_start (read : parser.parse t cap profile = .ok d)
    (data : CallerTables.Fits ops (some table)) (policy : budget.Policy)
    (quiet : ∀ g h p v, Initial t d ops g h p v → SkipsFetch v p d)
    (scan : ∀ root, d.root = some root → ∀ g h p v, Initial t d ops g h p v →
      ∀ a, graph.Graph.property v p.directive = .ok a →
        ∀ names, Words.Embeds v.names names → Words.Indexed names →
          ∃ xs : Sites, modules.discover.sites {v with names} a.name (start root) = .ok xs) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l ∧ l.modules.requests.val = [] ∧
      EntryResult l policy := by
  have prepared : ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l ∧ l.modules.requests.val = [] := by
    cases hit : d.root with
    | none =>
      obtain ⟨a,ok,idle⟩ := Idle.load read hit data policy
      exact ⟨a,ok,idle.image,idle.requests⟩
    | some root =>
      obtain ⟨a,ok,src,nil,_⟩ := without_requests read hit data policy quiet (scan root hit)
      exact ⟨a,ok,src,nil⟩
  obtain ⟨a,run,src,nil⟩ := prepared
  exact ⟨a,run,src,nil,entry_result read data run src (no_sources src nil)⟩

end RustM4.Configured.Unloaded
