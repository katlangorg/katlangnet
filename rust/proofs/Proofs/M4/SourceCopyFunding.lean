import Proofs.M4.SourceCopyCosts
import Proofs.M4.SourceCopyReturns

/-! Initial selection reuses a single estimate for all its possible
requests. Renewal has a separate estimate for its current graph
and an independent bound on its list of starting bodies. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source CopyWalk

variable {a b : Analysis} {i : graph.Instance}
  {c : Catalog a.program (alloc.vec.Vec.deref a.deferred.text)}

theorem CopyWalk.Catalog.first_copy (inside : i ∈ c.domain)
    (room : Room a.program c.space) : CopyReturns a (one_root i) := by
  obtain ⟨plan,domain,le⟩ := c.budget
  exact single_copy (a := a) (b := plan) (by rwa [domain]) (room.reduce le)

theorem CopyWalk.Catalog.begin_copy {r : materialization.Request}
    (inside : r.item.body ∈ c.domain) (room : Room a.program c.space)
    (same : b.program = a.program) (deferred : b.deferred = a.deferred) :
    CopyReturns b (one_root r.item.body) := by
  unfold CopyReturns
  rw [same,deferred]
  exact CopyWalk.Catalog.first_copy (a := a) inside room

theorem Priced.renew_from_catalog (prior : Priced a)
    {mark : Attempt} {spreads : Bool}
    (ready : ∀ m, Modules.forget a.modules mark = .ok m →
      scope.Scopes.entered a.scopes i = .ok true →
      ∀ roots, SelectedRoots {a with
          facts := {a.facts with spreads}
          modules := m
          exposure := {a.exposure with complete := false}} roots →
        ∃ rows : Catalog a.program (alloc.vec.Vec.deref a.deferred.text),
          roots.val ⊆ rows.domain ∧ a.program.bodies.val.length + roots.val.length ≤ Usize.max ∧
          Room a.program rows.space) :
    Renewal a mark spreads i := by
  apply prior.renew_from_budget
  intro m clear active roots selected
  obtain ⟨rows,inside,space,room⟩ := ready m clear active roots selected
  obtain ⟨plan,domain,le⟩ := rows.budget
  exact ⟨plan,by rwa [domain],space,room.reduce le⟩

end RustM4.Clauses
