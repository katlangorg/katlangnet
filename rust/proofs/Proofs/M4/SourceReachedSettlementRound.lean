import Proofs.M4.SourceReachedSettlementReads
import Proofs.M4.SourceReachedSettlementMarks

/-! The first round of the structure solver on an admitted program. The
names of the reads come from the stored words, and the Grace marks come from
the tokens of the sources. The queue run also needs the count of open
targets, which is a fact about the scope builder alone. -/

namespace RustM4.Configured.SourceReachedSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceAdmission.SourceBranches
open SourceScheduledSettlement

/-- The open targets of a body are recorded there, except perhaps one. -/
def Opened (g : graph.Graph) (s : scope.Scopes) : Prop :=
  ∀ i ∈ s.order.val, targets g i ≤ span s i + 1

/-- Every enrolled body can be visited first. -/
theorem first_visit (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) {v : «structure».Facts}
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
      Noted a.scopes u (span a.scopes i) ⦄ :=
  SourceScheduledSettlement.first_visit actions input start (input_reads input)
    (Marks.input_weighed actions input start) extend fresh admitted levels places paid listed new

/-- The first run of the queue returns, and a clean meter keeps the state of
the solver sound. -/
theorem first_drain (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (opens : Opened a.program a.scopes)
    {v : «structure».Facts}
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
    (keys : Aligned q.registered) (none : q.registered.entries.val = []) :
    ∃ z s w e c, «structure».solve.Queue.process q a.program a.scopes ⟨v,v⟩ v t =
        .ok (z,s,w,e,c) ∧ c.max_work = t.max_work ∧ t.work.val ≤ c.work.val ∧
      (c.failure = .none → ∃ u, (Steady a.program a.scopes a.scopes.order.val.length u s w e c ∧
        Schedule.Room u c) ∧ «structure».solve.Queue.next u s = .ok (.none,z) ∧
        z.entries.val = [] ∧ z.cursor = 0#usize) :=
  SourceScheduledSettlement.first_drain actions input start (input_reads input)
    (Marks.input_weighed actions input start) extend fresh admitted levels places paid part flags
    rows keys none opens

/-- The first round pays its charge and runs every cycle pass, or it ends the
solver with a stopped meter. -/
theorem first_round (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (opens : Opened a.program a.scopes)
    {v : «structure».Facts}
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
    (keys : Aligned q.registered) (none : q.registered.entries.val = []) (count : Usize) :
    (∃ s e w b, «structure».solve.run_loop0 a.program a.scopes v ⟨v,v⟩ t count q =
      .ok (s,e,w,b) ∧ b.failure ≠ .none) ∨
    ∃ z s w e c b, «structure».solve.Queue.process q a.program a.scopes ⟨v,v⟩ v t =
        .ok (z,s,w,e,c) ∧ budget.Meter.spend c count = .ok (true,b) ∧
      ∃ l1 f1 q1, Passes a.program s w e z l1 f1 q1 ∧
        Steady a.program a.scopes a.scopes.order.val.length q1 s l1 f1 b ∧
        Schedule.Room q1 b ∧ q1.cursor = 0#usize ∧
      ∃ l2 f2 q2, Receivers a.program s l1 f1 q1 l2 f2 q2 ∧
        Steady a.program a.scopes a.scopes.order.val.length q2 s l2 f2 b ∧
        Schedule.Room q2 b ∧ q2.cursor = 0#usize :=
  SourceScheduledSettlement.first_round actions input start (input_reads input)
    (Marks.input_weighed actions input start) extend fresh admitted levels places paid part flags
    rows keys none opens count

end RustM4.Configured.SourceReachedSettlement
