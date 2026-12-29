import Proofs.M4.IdleSource
import Proofs.M4.InactiveBegin

/-! No lexical items survived. This includes every source longer than
the parser limit. Use only the admitted caller-size bound for external
operations and resources. No parser-storage theorem is assumed. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Lowering RustM3

variable {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
  {inputs : Option modules.source.Inputs} {ops : Slice prelude.Operation}

theorem tokenless (read : parser.parse t cap profile = .ok d) (blank : d.tokens.val = [])
    (fit : CallerTables.Fits ops inputs) (policy : budget.Policy) :
    ∃ l a, acquire t d profile ops policy inputs = .ok l ∧
      Acquired t d profile ops inputs l ∧ l.root = none ∧
      l.modules.requests.val = [] ∧ l.modules.deferred.val = [] ∧
      katlang_kernel.begin l = .ok (a,none,none) := by
  obtain ⟨cost,nil,g,fresh,budget,_⟩ := ParserRoom.empty_with_cost read blank
  have room : Resources.Room d ops inputs := Resources.sufficient (by
    rw [cost]
    have := RustM2.room
    omega) fit
  obtain ⟨l,call,source,root,missing,cancelled,idle,pending,zero⟩ :=
    rootless budget fresh nil room profile policy
  have native : Catalogue l.program l.prelude ops := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cat,_⟩ := source
    exact cat
  have free : CallerTables.Fits ops none := by
    simp only [CallerTables.Fits] at fit
    simp [CallerTables.Fits,CallerTables.resources]
    omega
  obtain ⟨a,step⟩ := Configured.inactive_begin root missing cancelled native zero free
  exact ⟨l,a,call,source,root,idle,pending,step⟩

theorem overlong (t : Units) (cap : Usize) (profile : reader.Profile)
    (large : 2097152 < t.val.length) (fit : CallerTables.Fits ops inputs)
    (policy : budget.Policy) :
    ∃ d l a, parser.parse t cap profile = .ok d ∧ d.diagnostics.errors.val = 1 ∧
      acquire t d profile ops policy inputs = .ok l ∧
      Acquired t d profile ops inputs l ∧ l.root = none ∧
      l.modules.requests.val = [] ∧ l.modules.deferred.val = [] ∧
      katlang_kernel.begin l = .ok (a,none,none) := by
  obtain ⟨d,get,_,tokens,_,_,_,_,errors⟩ := source_limit t cap profile large
  obtain ⟨l,a,call,rest⟩ := tokenless get tokens fit policy
  exact ⟨d,l,a,get,errors,call,rest⟩

end RustM4.SourceImage
