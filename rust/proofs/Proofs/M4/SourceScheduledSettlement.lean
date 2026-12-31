import Proofs.M4.SourceScheduledSettlementReschedule
import Proofs.M4.SourceScheduledSettlementSeats
import Proofs.M4.SourceScheduledSettlementStart

/-! The structure solver starts from sound tables, its first visit
returns, and so do the first complete run of its queue and every cycle
pass of its first round. The analysis of an admitted opening supplies the
tables, the granted request bounds the queue, and all three layers stay
sound.

Three facts about the source and its scopes are still asked for. Every
plain read names a stored word. The grace marks above the reads of one
body fit into a counter. A body has at most one open target more than it
has recorded expressions. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceAdmission.SourceBranches

/-- The state in which the solver starts. -/
structure Opening (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) : Prop where
  ground : Ground g s 302
  held : Held g f
  provided : f.offers.provided.entries.val = []
  answers : f.offers.answers.entries.val = []
  inferred : s.inferred.entries.val = []
  excluded : s.excluded.entries.val = []

theorem opening_state (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (reads : Reads l.program)
    {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v) :
    Opening a.program a.scopes v := by
  obtain ⟨ground,rows⟩ := entry_ground actions input start reads
  obtain ⟨_,_,call,_,empty⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨_,facts,built⟩ := opened start
  obtain ⟨held,provided,answers⟩ := first_facts rows facts extend
  obtain ⟨t,make,_,none,_⟩ := Ownership.empty Unit
  have same := (Enrollment.first_exclusions built).1
  cases Result.ok_injective (make.symm.trans same)
  exact ⟨ground,held,provided,answers,empty,none⟩

/-- Every enrolled body can be visited first. The premises are the calls
that the solver makes before its first round. -/
theorem first_visit (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (reads : Reads l.program)
    (weighed : Weighed a.program a.scopes) {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    {n x y : Usize} {m t : budget.Meter} (fresh : scope.Scopes.fresh a.scopes = .ok n)
    (admitted : budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m))
    (levels : budget.scale (alloc.vec.Vec.len a.scopes.order) 8#usize = .ok x)
    (places : budget.scale n 4#usize = .ok y)
    (paid : budget.Meter.allocate m (core.num.Usize.saturating_add x y) = .ok (true,t))
    {i : graph.Instance} (listed : i ∈ a.scopes.order.val) {k : Usize}
    {seed : «structure».solve.Changes} (new : «structure».solve.Changes.new k = .ok seed) :
    «structure».solve.Layers.step ⟨v,v⟩ a.program a.scopes v i seed ⦃ w u e z =>
      Grown a.program 134217728 z.kept.val v w.raw ∧
      Grown a.program 134217728 z.kept.val v w.lower ∧
      Grown a.program 134217728 z.kept.val v e ∧
      (∀ d ∈ z.dependencies.val, d.val < a.program.bodies.val.length) ∧
      Noted a.scopes u (span a.scopes i) ⦄ := by
  obtain ⟨q,held,provided,answers,inferred,excluded⟩ :=
    opening_state actions input start reads extend
  obtain ⟨clean,_,storage,_⟩ := recorded admitted
  obtain ⟨limit,_,links⟩ := opened_meter start clean
  obtain ⟨_,few⟩ := granted (by rw [storage]; exact limit) levels places paid
  have here := (counted q fresh i listed).trans few
  have rows := (measured a.program i).trans ((opened start).1 ▸ links)
  have cost := toll_fits here rows
  have wide : 4227858447 < Usize.max := by scalar_tac
  have room : Roomy a.program 4227858447 0 v :=
    ⟨held,by simp only [answers,List.length_nil]; omega,by simp [provided]⟩
  cases Result.ok_injective new
  exact step_runs q weighed room room room (q.listed i listed) listed (by omega) (by omega)
    (by simp only [inferred,List.length_nil]; omega)
    (by simp only [excluded,List.length_nil]; omega) (by simpa using by omega) (by simp)
    (by simpa using cost) (by simp)

/-- The place of a stored body names that body in every opened analysis. -/
theorem opening_seats {l : Loaded} {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) : Seated a.program a.scopes :=
  build_seats ((opened start).1 ▸ (opened start).2.2)

/-- The first run of the queue returns. The premises are the calls and the
facts on the new queue that the solver has before its first round. One more
fact about the scopes is asked for. The open targets of a body are recorded
there, except perhaps one. -/
theorem first_drain (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (reads : Reads l.program)
    (weighed : Weighed a.program a.scopes) {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    {n x y : Usize} {m t : budget.Meter} (fresh : scope.Scopes.fresh a.scopes = .ok n)
    (admitted : budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m))
    (levels : budget.scale (alloc.vec.Vec.len a.scopes.order) 8#usize = .ok x)
    (places : budget.scale n 4#usize = .ok y)
    (paid : budget.Meter.allocate m (core.num.Usize.saturating_add x y) = .ok (true,t))
    {q : «structure».solve.Queue} (part : q.entries.val.Sublist a.scopes.order.val)
    (flags : q.waiting.val.length = a.scopes.order.val.length)
    (rows : q.listeners.val =
      List.replicate a.scopes.order.val.length (alloc.vec.Vec.new graph.Instance))
    (keys : Aligned q.registered) (none : q.registered.entries.val = [])
    (opens : ∀ i ∈ a.scopes.order.val, targets a.program i ≤ span a.scopes i + 1) :
    ∃ z s w e c, «structure».solve.Queue.process q a.program a.scopes ⟨v,v⟩ v t =
        .ok (z,s,w,e,c) ∧ c.max_work = t.max_work ∧ t.work.val ≤ c.work.val ∧
      (c.failure = .none → ∃ u, (Steady a.program a.scopes a.scopes.order.val.length u s w e c ∧
        Schedule.Room u c) ∧ «structure».solve.Queue.next u s = .ok (.none,z) ∧
        z.entries.val = [] ∧ z.cursor = 0#usize) := by
  obtain ⟨ground,held,provided,answers,inferred,excluded⟩ :=
    opening_state actions input start reads extend
  obtain ⟨clean,_,storage,kept⟩ := recorded admitted
  obtain ⟨limit,zero,_⟩ := opened_meter start clean
  obtain ⟨wide,few⟩ := granted (by rw [storage]; exact limit) levels places paid
  obtain ⟨_,_,top,_⟩ := allocated paid
  obtain ⟨room,_,_⟩ := kept_storage paid (by rw [kept,zero]; exact Nat.zero_le _)
  have blank : ∀ row ∈ q.listeners.val, row.val = [] := by
    intro row hit
    rw [rows] at hit
    cases List.eq_of_mem_replicate hit
    rfl
  have layer : Layered a.program t v := ⟨held,by simp [answers],by simp [provided]⟩
  have small : 3*a.scopes.order.val.length ≤ Usize.max := by
    have : 16777216 < Usize.max := by scalar_tac
    simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at wide
    omega
  have seats := opening_seats start
  refine drain_runs ⟨fun i hit => (counted ground fresh i hit).trans few,opens,
      fun i k low place => (List.getElem?_eq_some_iff.mp (seats i k low place)).choose⟩
    ⟨ground,weighed,rfl,⟨?_,?_,keys,fun _ => by simp [none]⟩,⟨fun i hit => part.subset hit,?_⟩,
      by simp [rows],layer,layer,layer,by rw [top,storage]; exact limit,room,by simp [inferred],
      by simp [excluded]⟩ (Schedule.room_start part flags small t)
  · intro i hit
    rw [ground.levels]
    exact ground.listed i (part.subset hit)
  · intro row hit
    simp [blank row hit]
  · intro row hit
    simp [blank row hit]

/-- The first round of the solver runs its queue and pays its own charge. A
refused charge ends the solver with a stopped meter. After a paid charge all
cycle passes of the round return. The passes over receivers follow only when
the queue is still empty, but they return in any case. -/
theorem first_round (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (reads : Reads l.program)
    (weighed : Weighed a.program a.scopes) {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    {n x y : Usize} {m t : budget.Meter} (fresh : scope.Scopes.fresh a.scopes = .ok n)
    (admitted : budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m))
    (levels : budget.scale (alloc.vec.Vec.len a.scopes.order) 8#usize = .ok x)
    (places : budget.scale n 4#usize = .ok y)
    (paid : budget.Meter.allocate m (core.num.Usize.saturating_add x y) = .ok (true,t))
    {q : «structure».solve.Queue} (part : q.entries.val.Sublist a.scopes.order.val)
    (flags : q.waiting.val.length = a.scopes.order.val.length)
    (rows : q.listeners.val =
      List.replicate a.scopes.order.val.length (alloc.vec.Vec.new graph.Instance))
    (keys : Aligned q.registered) (none : q.registered.entries.val = [])
    (opens : ∀ i ∈ a.scopes.order.val, targets a.program i ≤ span a.scopes i + 1)
    (count : Usize) :
    (∃ s e w b, «structure».solve.run_loop0 a.program a.scopes v ⟨v,v⟩ t count q =
      .ok (s,e,w,b) ∧ b.failure ≠ .none) ∨
    ∃ z s w e c b, «structure».solve.Queue.process q a.program a.scopes ⟨v,v⟩ v t =
        .ok (z,s,w,e,c) ∧ budget.Meter.spend c count = .ok (true,b) ∧
      ∃ l1 f1 q1, Passes a.program s w e z l1 f1 q1 ∧
        Steady a.program a.scopes a.scopes.order.val.length q1 s l1 f1 b ∧
        Schedule.Room q1 b ∧ q1.cursor = 0#usize ∧
      ∃ l2 f2 q2, Receivers a.program s l1 f1 q1 l2 f2 q2 ∧
        Steady a.program a.scopes a.scopes.order.val.length q2 s l2 f2 b ∧
        Schedule.Room q2 b ∧ q2.cursor = 0#usize := by
  obtain ⟨z,s,w,e,c,run,_,_,keep⟩ := first_drain actions input start reads weighed extend fresh
    admitted levels places paid part flags rows keys none opens
  obtain ⟨granted,b,charge,_⟩ := SourceScheduledProcess.spend c count
  cases granted with
  | false => exact .inl ⟨s,e,w,b,refused_round run charge⟩
  | true =>
  refine .inr ⟨z,s,w,e,c,b,run,charge,?_⟩
  obtain ⟨u,⟨steady,room⟩,next,_,cursor⟩ := keep (spent charge).1
  have seats := opening_seats start
  obtain ⟨state,left⟩ := steady.emptied room next
  obtain ⟨state,left,_⟩ := state.paid left charge
  obtain ⟨l1,f1,q1,calls,state,left,at_⟩ := state.passes seats left
  obtain ⟨l2,f2,q2,more,last,rest,end_⟩ := state.receivers seats left
  exact ⟨l1,f1,q1,calls,state,left,at_.trans cursor,l2,f2,q2,more,last,rest,
    end_.trans (at_.trans cursor)⟩

end RustM4.Configured.SourceScheduledSettlement
