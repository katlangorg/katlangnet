import Proofs.M4.RootlessStart

/-! No syntax root. A supplied resource table may add words to
the dictionary. Neither loader path adds an error or marks the
original report buffer refused. Retain all parser diagnostics. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage

theorem notices {t d profile ops policy inputs l}
    (call : acquire t d profile ops policy inputs = .ok l)
    (idle : Rootless t d profile ops inputs l) :
    reports.Reports.new d.diagnostics = .ok l.initial ∧ l.initial.refused = false := by
  have root := idle.root
  obtain ⟨_,_,_,_,_,blank,put,_,_,_,build,_,cat,_⟩ := idle.image
  rw [acquire] at call
  obtain ⟨_,first,call⟩ := returned call
  cases Result.ok_injective (blank.symm.trans first)
  obtain ⟨⟨_,_⟩,append,call⟩ := returned call
  have graph := (Prod.mk.inj (Result.ok_injective (put.symm.trans append))).2
  cases graph
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,install,call⟩ := returned call
  obtain ⟨same,rfl⟩ := Prod.mk.inj (Result.ok_injective (build.symm.trans install))
  rw [same] at cat
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨r,reports,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  dsimp only at root
  rw [root] at load
  have flag : r.refused = false := by
    simp only [katlang_kernel.reports.Reports.new,lift,bind_ok,scope.Index.new,catalog.Catalog.new] at reports
    cases Result.ok_injective reports
    rfl
  cases inputs with
  | none =>
    simp only [modules.acquire.load,modules.source.Modules.new,absent cat r,bind_ok,uncurry_apply_pair] at load
    cases Result.ok_injective load
    exact ⟨reports,flag⟩
  | some table =>
    rw [modules.acquire.load] at load
    obtain ⟨⟨_,_⟩,_,load⟩ := returned load
    cases Result.ok_injective load
    exact ⟨reports,flag⟩

end RustM4.Configured.Idle
