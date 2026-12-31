import Proofs.M4.SourceScheduledQueue
import Proofs.M4.SourceScheduleInitial

/-! Enter the solver with the exact extension at this entry. The main
loop is required only on the path through both successful charges. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Ownership SourceAdmission.SourceBranches

def Sweeps : Prop :=
  ∀ l, Input l → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
    ∀ v, «structure».Facts.extend a.facts a.program a.scopes = .ok v →
    ∀ n m x y t q,
      scope.Scopes.fresh a.scopes = .ok n →
      budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m) →
      budget.scale (alloc.vec.Vec.len a.scopes.order) 8#usize = .ok x →
      budget.scale n 4#usize = .ok y →
      budget.Meter.allocate m (core.num.Usize.saturating_add x y) = .ok (true,t) →
      «structure».solve.Queue.new a.scopes = .ok q →
      q.cursor = 0#usize → q.entries.val.Sublist a.scopes.order.val →
      q.waiting.val.length = a.scopes.order.val.length →
      q.listeners.val =
        List.replicate a.scopes.order.val.length (alloc.vec.Vec.new graph.Instance) →
      Aligned q.registered → q.registered.entries.val = [] →
      ∃ s f k b, «structure».solve.run_loop0 a.program a.scopes v ⟨v,v⟩ t
          (alloc.vec.Vec.len a.scopes.order) q = .ok (s,f,k,b) ∧
        (b.failure = none → ∃ z, «structure».solve.finish a.program s f b = .ok z)

theorem solver (actions : Expansion.ParserJobs.Actions) (sweeps : Sweeps)
    {l : Loaded} (input : Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    ∃ v z, «structure».Facts.extend a.facts a.program a.scopes = .ok v ∧
      «structure».solve.run a.program a.scopes v a.deferred.layers a.meter = .ok z := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨v,extend⟩ := initial_tables actions input start
  obtain ⟨z,run⟩ := source_scheduled_run single.single live input start extend
    (sweeps l input a old start v extend)
  exact ⟨v,z,extend,run⟩

end RustM4.Configured.Schedule
