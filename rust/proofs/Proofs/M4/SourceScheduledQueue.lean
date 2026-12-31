import Proofs.M4.FlagInspection
import Proofs.M4.RootlessStart
import Proofs.M4.SourceScheduleStages
import Proofs.M4.SourceScheduledEntry
import Proofs.M4.SourceScheduledQueueGuards
import Proofs.M4.SourceScheduledQueueLoops

/-! Enter the structure solver on the analysis that `begin` returned. The
scope origins make every handle in the order readable, so the occurrence
count and the first queue return. The analysis starts from the same table
that the loader saved in both layers. One returned extension therefore
fixes both working layers before the sweep. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceAdmission.SourceBranches

namespace SourceScheduledQueue

private theorem stored {g : graph.Graph} {s : scope.Scopes} {xs : List graph.Instance}
    (order : FixedMiss.FlagOrder g s xs) : Stored s xs := by
  induction order with
  | nil => intro i mem; cases mem
  | cons read _ _ _ _ ih =>
    intro i mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,read⟩
    exact ih i later

/-- `begin` computes again the one table that the loader saved in both layers. -/
private theorem layers {l : Loaded} {m reason a old}
    (made : «structure».solve.Layers.new l.prelude = .ok l.deferred.layers)
    (opened : Absent.Opened l m reason a old) : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
  rw [«structure».solve.Layers.new,opened.facts,bind_ok] at made
  rw [opened.saved]
  exact (Result.ok_injective made).symm

end SourceScheduledQueue

/-- The first lookup evidence is enough. The flags are only counted, since
any accepted offer sets one. -/
theorem source_scheduled_queue {l : Loaded} {s : scope.Scopes} (lookup : FirstLookup l s) :
    ∃ n q, scope.Scopes.fresh s = .ok n ∧ «structure».solve.Queue.new s = .ok q ∧
      q.cursor = 0#usize ∧ q.entries.val.Sublist s.order.val ∧
      q.waiting.val.length = s.order.val.length ∧
      q.listeners.val = List.replicate s.order.val.length (alloc.vec.Vec.new graph.Instance) ∧
      Aligned q.registered ∧ q.registered.entries.val = [] := by
  have ready := SourceScheduledQueue.stored (FixedMiss.FlagOrder.origins lookup.owners)
  obtain ⟨n,count⟩ := SourceScheduledQueue.fresh ready
  obtain ⟨q,queue⟩ := SourceScheduledQueue.created ready
  exact ⟨n,q,count,queue⟩

/-- The solver returns once the sweep returns from the reached queue and
layers. A sweep that stops the meter needs no finishing pass. -/
theorem source_scheduled_run (one : OneDocument) (live : LiveDeclarations)
    {l : Loaded} {a : Analysis} {old} {v : «structure».Facts}
    (input : Schedule.Input l)
    (start : katlang_kernel.begin l = .ok (a,old,l.root))
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    (sweep : ∀ n m x y t q,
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
        (b.failure = none → ∃ z, «structure».solve.finish a.program s f b = .ok z)) :
    ∃ z, «structure».solve.run a.program a.scopes v a.deferred.layers a.meter = .ok z := by
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,run,image,_,active⟩ := input
  obtain ⟨_,_,_,_,opened,again,_,lookup,_⟩ :=
    SourceScheduledEntry.opened one live fit legal parse (by simp [root]) run image active
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨n,q,fresh,queue,cursor,entries,waiting,rows,aligned,empty⟩ :=
    source_scheduled_queue lookup
  rw [SourceScheduledQueue.layers (Idle.settings run).2 opened]
  exact SourceScheduledQueue.guarded fresh queue extend fun m x y t record wide deep store =>
    sweep n m x y t q fresh record wide deep store queue cursor entries waiting rows aligned empty

end RustM4.Configured
