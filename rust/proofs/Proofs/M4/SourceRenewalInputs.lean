import Proofs.M4.SourceClauseRenewRoots
import Proofs.M4.SourceClauseExit

/-! Bound the list of roots passed to the copy and identify exactly
which completed sources supplied them. Two sources can supply the
same root. No test on the source's own current level replaces the
production test on its closure. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.source

structure SelectedRoots (a : Analysis) (rs : Vec graph.Instance) : Prop where
  bound : rs.val.length ≤ a.modules.sources.val.length
  listed : ∀ i, i ∈ rs.val ↔ ∃ x ∈ a.modules.sources.val, x.completed = true ∧
    x.root = some i ∧ materialization.used a (alloc.vec.Vec.deref x.closure) = .ok true

theorem at_renewal (a : Analysis) :
    ∃ roots, SelectedRoots a roots ∧
      materialization.renew_loop0 ⟨alloc.vec.Vec.deref a.modules.sources,0⟩
        a.deferred a.clause a.admission a.document a.program a.root a.region a.prelude
        a.scopes a.facts a.meter a.map a.selection a.provisional a.structural
        a.modules.enabled a.modules.syntax_blocked a.modules.missing a.modules.cancelled
        a.modules.requests a.modules.sources a.modules.splices a.modules.deferred
        a.modules.aggregate a.modules.published a.withheld a.reports a.rewrites a.exposure
        (alloc.vec.Vec.new graph.Instance) = .ok roots := by
  have rest : Rest ⟨alloc.vec.Vec.deref a.modules.sources,0⟩ a.modules.sources.val := by
    simp [Rest]
  obtain ⟨rs,keep,run,read,eq⟩ := source_clause_renew_roots a rest
  refine ⟨rs,⟨?_,?_⟩,run⟩
  · rw [eq]
    exact List.length_filterMap_le ..
  intro i
  rw [eq,List.mem_filterMap]
  constructor
  · rintro ⟨x,mem,hit⟩
    split at hit
    next yes =>
      obtain ⟨complete,used⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨x,mem,complete,hit,(read x).trans (congrArg _ used)⟩
    contradiction
  rintro ⟨x,mem,complete,root,used⟩
  have yes := Result.ok_injective ((read x).symm.trans used)
  exact ⟨x,mem,by simp [complete,yes,root]⟩

end RustM4.Clauses
