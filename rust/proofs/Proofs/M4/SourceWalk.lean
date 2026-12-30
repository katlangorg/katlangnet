import Proofs.M4.HostLayout
import Proofs.M4.BudgetRoutes

/-! Addressed source graphs have the same edges as host graphs.
Use the source charges for both depth thresholds. Recompute the
profile-specific transition cost on each edge. -/

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural

variable {g : graph.Graph} {n : Nat}

theorem Traversable.source (t : Traversable g n) (id : graph.Instance)
    (root : id.val < g.bodies.val.length) (composed : Bool) :
    ∃ d reason, Layout g .Source d ∧ d.nodes = vertices g ∧
      preflight.source g (some id) composed = .ok reason ∧
      (reason = none ↔ Below d (.Body id) 300) ∧
      (∀ err, reason = some err ↔ SourceFault g d (.Body id) composed err) := by
  obtain ⟨d,_,layout,_,same,_⟩ := t.profile .Source
  have start : preflight.Part.Body id ∈ d.nodes := by
    rw [same,within]
    exact root
  obtain ⟨reason,run,ok,fault⟩ := Structural.source layout start composed
  exact ⟨d,reason,layout,same,run,ok,fault⟩

theorem Addressed.source (t : Addressed g n) (id : graph.Instance)
    (root : id.val < g.bodies.val.length) (composed : Bool) :
    ∃ d reason, Layout g .Source d ∧ d.nodes = vertices g ∧
      preflight.source g (some id) composed = .ok reason ∧
      (reason = none ↔ Below d (.Body id) 300) ∧
      (∀ err, reason = some err ↔ SourceFault g d (.Body id) composed err) :=
  t.traversable.source id root composed

end RustM4.Host.Storage
