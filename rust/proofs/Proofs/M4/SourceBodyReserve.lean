import Proofs.M4.SourceBodyBudget

/-! Address space for a returned body, starting only with the construction
bound on visits actually reached after installation. No assumption on
the validity of the post-visit row index is needed to count its rows. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2 SourceScheduledReadings
open RustM4.Applied (State Prefix Visits)

variable {a z : State} {env : scope.Scopes} {sel : signature.Selection}
  {i : graph.Instance} {l : scope.Level} {ns : List graph.Node} {later : Nat}

def AfterInstall (env : scope.Scopes) (sel : signature.Selection)
    (i : graph.Instance) (a : State) : Prop :=
  ∀ r h t, rewrite.Rewrites.install a.log a.program sel i a.meter = .ok (r,h,t) →
    t.failure = none → OnPath env sel i ⟨h,a.map,t,r⟩ (Orders sel i)

theorem source_body_budget (level : scope.Scopes.level env i = .ok l)
    (run : rewrite.Rewrites.body a.log a.program a.map env sel i a.meter =
      .ok (z.log,z.program,z.map,z.meter))
    (start : Remaining a (l.written.val.length + 1 + later))
    (count : l.written.val.length + 1 + later ≤ 33554432)
    (built : AfterInstall env sel i a) :
    ∃ g cost, Publication g z.program cost ∧ cost ≤ 2 * (l.written.val.length + 1) ∧
      extent z.program = extent g + cost ∧
      extent g ≤ 3107979280 ∧ extent z.program + 2 * later ≤ Usize.max ∧
      (z.meter.failure = none →
        Remaining z later ∧
        extent z.program + a.meter.storage.val ≤ extent a.program + z.meter.storage.val + cost) := by
  obtain ⟨r,h,t,log,g,cost,install,same,walk,pub,limit,added,_⟩ := source_body_trail level run
  obtain ⟨⟨kept,_⟩,age⟩ := source_install_extent (a := a) (b := ⟨h,a.map,t,r⟩) (sel := sel) (i := i) install
  change extent h = extent a.program at kept
  change Aged a.meter t at age
  let u : State := ⟨h,a.map,t,log⟩
  let v : State := {z with program := g}
  have before : Remaining u (l.written.val.length + 1 + later) := by
    apply start.next age
    change extent h + _ ≤ _ + t.storage.val
    rw [kept]
    exact Nat.add_le_add_left age.spent _
  have path : OnPath env sel i u (Orders sel i) := by
    by_cases clear : t.failure = none
    · unfold u
      rw [same clear]
      exact built _ _ _ install clear
    intro _ _ _ _ _ _ prior clean
    exact (clear ((source_visits_age prior).clean clean)).elim
  have bound : extent g ≤ 3107979280 := (source_prefix_space walk before.reserve path).1
  have platform := RustM3.Driver.platform
  refine ⟨g,cost,pub,limit,added,bound,by omega,?_⟩
  intro clear
  have after : Remaining v (l.written.val.length + 1 + later) :=
    source_paid_prefix walk before path clear
  have avail := after.2
  change extent g + (z.meter.max_storage.val - z.meter.storage.val) +
    2 * (l.written.val.length + 1 + later) ≤ 692060160 at avail
  have used := ((source_prefix_space walk before.reserve path).2 clear).2
  change extent g + t.storage.val ≤ extent h + z.meter.storage.val at used
  have spent := age.spent
  exact ⟨⟨after.1,by omega⟩,by omega⟩

end RustM4.Configured.SourceGraphRoom
