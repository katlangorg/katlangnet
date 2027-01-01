import Proofs.M4.SourceEnteringOrigins

/-! What `Rests` needs besides the first build. The levels, the sites, the parents and the place of
the clause are proved in `final_scopes`. The index of the parameter lists is extended by `complete`
at the end of the first analysis, so it needs the facts of the stages in between. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion
open Ownership

/-- About the first analysis: the accepted program has each parameter list that the scopes have a
mark for, a marked list has exactly its names in the index, and the lists of the levels are short. -/
def Tallies : Prop := ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → ∀ a,
    with_modules t cap profile ops policy (some table) = .ok a →
    a.admission = some .Admitted → Eligible a →
      a.scopes.indexed.val.length ≤ a.program.patterns.val.length ∧
        Directory a.program a.scopes ∧ Slight a.program a.scopes

/-- The old scopes, from the facts of the first build and the index. -/
theorem rests_of (left : Tallies) : Rests := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
  obtain ⟨indexed,directory,slight⟩ := left _ _ _ _ _ _ fit legal _ call admitted ok.1
  obtain ⟨built,tables⟩ := final_scopes fit legal call admitted ok.1
  obtain ⟨l,family,index,item,level,_,ingress,_,rfl⟩ := arm
  obtain ⟨alive,slot⟩ := built.seats.arms l (List.mem_of_getElem? level) family index ingress
  exact ⟨Nat.le_of_eq built.size,built.seats.slots,indexed,built.seats.blank,built.above,
    built.routes.entries,fun n q read => (built.routes.sites n q read).2,tables,directory,
    built.outer,alive,slot,built.directive,built.carried,slight⟩

end RustM4.Configured.SourceEntering
