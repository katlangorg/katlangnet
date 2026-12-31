import Proofs.M4.SourceScheduleSolver
import Proofs.M4.SourceReachedSettlementReads
import Proofs.M4.SourceReachedSettlementTree
import Proofs.M4.SourceReachedSettlementTerms
import Proofs.M4.SourceReachedSettlementParts
import Proofs.M4.SourceReachedSettlementNames
import Proofs.M4.SourceReachedSettlementTokens
import Proofs.M4.SourceReachedSettlementLedger
import Proofs.M4.SourceReachedSettlementMarks
import Proofs.M4.SourceReachedSettlementRound
import Proofs.M4.SourceReachedSettlementSets
import Proofs.M4.SourceReachedSettlementCovers
import Proofs.M4.SourceReachedSettlementPaths
import Proofs.M4.SourceReachedSettlementRefine
import Proofs.M4.SourceReachedSettlementClose
import Proofs.M4.SourceReachedSettlementObserve
import Proofs.M4.SourceReachedSettlementAgreement
import Proofs.M4.SourceReachedSettlementVotes
import Proofs.M4.SourceReachedSettlementStill
import Proofs.M4.SourceReachedSettlementBlank
import Proofs.M4.SourceReachedSettlementFinish
import Proofs.M4.SourceReachedSettlementLoop
import Proofs.M4.SourceReachedSettlementRoom

/-! The structure solver returns on an admitted program. The opening supplies
sound tables, a paid queue and no excluded name, every round keeps that state
or ends the loop, and the end of the solver returns from it.

Two facts are still asked for. The open targets of a body are recorded there,
except perhaps one. When the work limit reaches the end of the counter, which
only a 32 bit target allows, the first charge must also leave room for the
waits of agreement. -/

namespace RustM4.Configured.SourceReachedSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceAdmission.SourceBranches
open SourceScheduledSettlement
open katlang_kernel.«structure».solve (Queue)

/-- The state in which the loop starts, from the calls before it. -/
theorem opening_ready (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    {n x y : Usize} {m t : budget.Meter}
    (admitted : budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m))
    (levels : budget.scale (alloc.vec.Vec.len a.scopes.order) 8#usize = .ok x)
    (places : budget.scale n 4#usize = .ok y)
    (paid : budget.Meter.allocate m (core.num.Usize.saturating_add x y) = .ok (true,t))
    {q : Queue} (part : q.entries.val.Sublist a.scopes.order.val)
    (flags : q.waiting.val.length = a.scopes.order.val.length)
    (rows : q.listeners.val =
      List.replicate a.scopes.order.val.length (alloc.vec.Vec.new graph.Instance))
    (keys : Aligned q.registered) (none : q.registered.entries.val = []) :
    Ready a.program a.scopes a.scopes.order.val.length q a.scopes ⟨v,v⟩ v t := by
  obtain ⟨ground,held,provided,answers,inferred,excluded⟩ :=
    opening_state actions input start (input_reads input) extend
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
  obtain ⟨blank_,brief⟩ := Still.extended (z := a.scopes) (opened start).2.1 extend
  have lacks : Neat a.scopes t v := ⟨fun _ => by rw [blank_]; exact Nat.zero_le _,brief⟩
  refine ⟨⟨ground,Marks.input_weighed actions input start,rfl,⟨?_,?_,keys,fun _ => by simp [none]⟩,
      ⟨fun i hit => part.subset hit,?_⟩,by simp [rows],layer,layer,layer,
      by rw [top,storage]; exact limit,room,by simp [inferred],by simp [excluded]⟩,
    Schedule.room_start part flags small t,lacks,lacks,lacks⟩
  · intro i hit
    rw [ground.levels]
    exact ground.listed i (part.subset hit)
  · intro row hit
    simp [blank row hit]
  · intro row hit
    simp [blank row hit]

/-- If the work limit reaches the end of the counter, then the first run of the
queue and its charge leave the room for the waits of agreement. -/
def Narrow (g : graph.Graph) (z : scope.Scopes) (v : «structure».Facts) (t : budget.Meter)
    (q : Queue) : Prop :=
  Usize.max < t.max_work.val + 4194609 → ∀ x s w e c b,
    Queue.process q g z ⟨v,v⟩ v t = .ok (x,s,w,e,c) →
    budget.Meter.spend c (alloc.vec.Vec.len z.order) = .ok (true,b) → Spare g z b

/-- On a 64 bit target no such limit exists. -/
theorem narrow_wide (wide : Usize.max ≠ 4294967295) {l : Loaded} {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) {v : «structure».Facts}
    {x : Usize} {m t : budget.Meter} {q : Queue}
    (admitted : budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m))
    (paid : budget.Meter.allocate m x = .ok (true,t)) :
    Narrow a.program a.scopes v t q := fun tight => by
  have limit : t.max_work.val ≤ 171798708224 := by
    rw [allocated_work paid,recorded_work admitted]
    exact opened_work start (recorded admitted).1
  have := wide_limit wide limit
  omega

/-- The whole loop returns from the real opening, and a clean meter keeps the
state between two rounds. -/
theorem solver_loop (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (opens : Opened a.program a.scopes)
    {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    {n x y : Usize} {m t : budget.Meter} (fresh : scope.Scopes.fresh a.scopes = .ok n)
    (admitted : budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m))
    (levels : budget.scale (alloc.vec.Vec.len a.scopes.order) 8#usize = .ok x)
    (places : budget.scale n 4#usize = .ok y)
    (paid : budget.Meter.allocate m (core.num.Usize.saturating_add x y) = .ok (true,t))
    {q : Queue} (part : q.entries.val.Sublist a.scopes.order.val)
    (flags : q.waiting.val.length = a.scopes.order.val.length)
    (rows : q.listeners.val =
      List.replicate a.scopes.order.val.length (alloc.vec.Vec.new graph.Instance))
    (keys : Aligned q.registered) (none : q.registered.entries.val = [])
    (narrow : Narrow a.program a.scopes v t q) :
    ∃ s f k b, «structure».solve.run_loop0 a.program a.scopes v ⟨v,v⟩ t
        (alloc.vec.Vec.len a.scopes.order) q = .ok (s,f,k,b) ∧
      (b.failure = .none → ∃ w,
        Ready a.program a.scopes a.scopes.order.val.length w s k f b) := by
  have ready := opening_ready actions input start extend admitted levels places paid part
    flags rows keys none
  obtain ⟨clean,_,storage,_⟩ := recorded admitted
  obtain ⟨limit,_,_⟩ := opened_meter start clean
  obtain ⟨wide,few⟩ := granted (by rw [storage]; exact limit) levels places paid
  have seats := opening_seats start
  have spans := fun i hit => (counted ready.steady.ground fresh i hit).trans few
  have sized : Sized a.program a.scopes a.scopes.order.val.length :=
    ⟨spans,opens,
      fun i k low place => (List.getElem?_eq_some_iff.mp (seats i k low place)).choose⟩
  have order : a.scopes.order.val.length ≤ 2097152 := by
    simpa only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] using wide
  have bodies : a.program.bodies.val.length < Usize.max :=
    (opened start).1 ▸ starting_room start clean
  have run := ready.runs sized seats bodies (count := alloc.vec.Vec.len a.scopes.order)
    (by simp) (fun x s w e c b drained charged => ?_)
  · obtain ⟨⟨s,f,k,b⟩,call,keep⟩ := finishes run
    exact ⟨s,f,k,b,call,keep⟩
  · by_cases tight : Usize.max < t.max_work.val + 4194609
    · exact narrow tight x s w e c b drained charged
    · obtain ⟨_,_,_,_,_,again,cap,_⟩ := drain_runs sized ready.steady ready.room
      cases Result.ok_injective (again.symm.trans drained)
      refine free_spare ?_ (fun i hit => (opens i hit).trans (by have := spans i hit; omega))
        order
      rw [(Still.spent_clean charged).cap,cap]
      omega

/-- The loop and its end return from the real opening. A clean loop leaves sound
scopes and facts to the passes after the solver. -/
theorem solver_finishes (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (opens : Opened a.program a.scopes)
    {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    {n x y : Usize} {m t : budget.Meter} (fresh : scope.Scopes.fresh a.scopes = .ok n)
    (admitted : budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m))
    (levels : budget.scale (alloc.vec.Vec.len a.scopes.order) 8#usize = .ok x)
    (places : budget.scale n 4#usize = .ok y)
    (paid : budget.Meter.allocate m (core.num.Usize.saturating_add x y) = .ok (true,t))
    {q : Queue} (part : q.entries.val.Sublist a.scopes.order.val)
    (flags : q.waiting.val.length = a.scopes.order.val.length)
    (rows : q.listeners.val =
      List.replicate a.scopes.order.val.length (alloc.vec.Vec.new graph.Instance))
    (keys : Aligned q.registered) (none : q.registered.entries.val = [])
    (narrow : Narrow a.program a.scopes v t q) :
    ∃ s f k b, «structure».solve.run_loop0 a.program a.scopes v ⟨v,v⟩ t
        (alloc.vec.Vec.len a.scopes.order) q = .ok (s,f,k,b) ∧
      (b.failure = .none → ∃ u h c k, «structure».solve.finish a.program s f b = .ok (u,h,c) ∧
        Left a.program s k u h) := by
  obtain ⟨s,f,k,b,run,keep⟩ := solver_loop actions input start opens extend fresh admitted levels
    places paid part flags rows keys none narrow
  refine ⟨s,f,k,b,run,fun clean => ?_⟩
  obtain ⟨w,ready⟩ := keep clean
  have first := (opening_ready actions input start extend admitted levels places paid part
    flags rows keys none).steady.ground
  obtain ⟨good,_,storage,_⟩ := recorded admitted
  obtain ⟨limit,_,_⟩ := opened_meter start good
  obtain ⟨_,few⟩ := granted (by rw [storage]; exact limit) levels places paid
  have wide : 4294967295 ≤ Usize.max := by scalar_tac
  have all := counted_total first fresh (by omega)
  have state := ready.steady
  have order : s.order = a.scopes.order := by rw [state.same]
  have cells : ∀ i, span s i = span a.scopes i := fun i => by rw [state.same]; rfl
  have sum : total s s.order.val = total a.scopes a.scopes.order.val := by
    rw [order]
    unfold total
    rw [List.map_congr_left (fun i _ => cells i)]
  have top : b.work.val ≤ Usize.max := by scalar_tac
  have chosen := state.chosen
  have refused := state.refused
  exact finish_runs state.ground state.formation
    (fun i x hit => by rw [cells]; exact ready.formation.2 i x hit) state.limit state.stored
    (fun i hit => by rw [cells]; exact (counted first fresh i (by rwa [← order])).trans few)
    (fun i hit => by rw [cells]; exact opens i (by rwa [← order]))
    (by rw [sum]; omega) (by rw [sum]; omega)

/-- `begin` computes again the one table that the loader saved in both layers. -/
private theorem saved_layers {l : Loaded} {m reason a old}
    (made : «structure».solve.Layers.new l.prelude = .ok l.deferred.layers)
    (opened : Absent.Opened l m reason a old) : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
  rw [«structure».solve.Layers.new,opened.facts,bind_ok] at made
  rw [opened.saved]
  exact (Result.ok_injective made).symm

private theorem refused_record {m t : budget.Meter} {n : Usize}
    (run : budget.Meter.record m n = .ok (false,t)) : t.failure ≠ .none := by
  rw [budget.Meter.record] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,_,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨flag,rfl⟩ := last
  intro clean
  simp [clean] at flag

private theorem refused_storage {m t : budget.Meter} {n : Usize}
    (run : budget.Meter.allocate m n = .ok (false,t)) : t.failure ≠ .none := by
  rw [budget.Meter.allocate] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,_,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨flag,rfl⟩ := last
  intro clean
  simp [clean] at flag

/-- A clean result of the whole solver has sound scopes and facts. From this
state the passes that order inputs and check opened regions start. -/
theorem solver_leaves (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (opens : Opened a.program a.scopes)
    {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    (narrow : ∀ m x t q,
      budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m) →
      budget.Meter.allocate m x = .ok (true,t) → Queue.new a.scopes = .ok q →
      Narrow a.program a.scopes v t q)
    {s : scope.Scopes} {f : «structure».Facts} {k : «structure».solve.Layers} {b : budget.Meter}
    (run : «structure».solve.run a.program a.scopes v a.deferred.layers a.meter = .ok (s,f,k,b))
    (clean : b.failure = .none) : ∃ r n, Left a.program r n s f := by
  obtain ⟨single,_,live⟩ := actions.documents
  have known := input
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,load,image,_,active⟩ := known
  obtain ⟨_,_,_,_,opened,again,_,lookup,_⟩ :=
    SourceScheduledEntry.opened single.single live fit legal parse (by simp [root]) load image active
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨n,q,fresh,queue,_,entries,waiting,rows,aligned,empty⟩ := source_scheduled_queue lookup
  rw [saved_layers (Idle.settings load).2 opened] at run
  unfold «structure».solve.run at run
  simp only [fresh,bind_ok] at run
  obtain ⟨⟨entered,c⟩,record,run⟩ := returned run
  cases entered with
  | false => cases Result.ok_injective run; exact absurd clean (refused_record record)
  | true =>
  obtain ⟨x,wide,run⟩ := returned run
  obtain ⟨y,deep,run⟩ := returned run
  obtain ⟨_,sum,run⟩ := returned run
  cases Result.ok_injective sum
  obtain ⟨⟨paid,t⟩,store,run⟩ := returned run
  cases paid with
  | false => cases Result.ok_injective run; exact absurd clean (refused_storage store)
  | true =>
  obtain ⟨_,made,run⟩ := returned run
  cases Result.ok_injective (made.symm.trans queue)
  obtain ⟨_,one,run⟩ := returned run
  cases Result.ok_injective (one.symm.trans extend)
  obtain ⟨_,two,run⟩ := returned run
  cases Result.ok_injective (two.symm.trans extend)
  obtain ⟨⟨s1,f1,k1,b1⟩,loop,run⟩ := returned run
  obtain ⟨_,_,_,_,same,keep⟩ := solver_finishes actions input start opens extend fresh record wide
    deep store entries waiting rows aligned empty (narrow c _ t q record store queue)
  cases Result.ok_injective (same.symm.trans loop)
  simp only [uncurry_apply_pair] at run
  split at run
  · next still =>
    obtain ⟨u,h,_,m,done,left⟩ := keep (by simpa using still)
    obtain ⟨⟨_,_,_⟩,call,run⟩ := returned run
    cases Result.ok_injective (call.symm.trans done)
    cases Result.ok_injective run
    exact ⟨_,m,left⟩
  · next still =>
    cases Result.ok_injective run
    exact absurd (by simp [clean]) still

end RustM4.Configured.SourceReachedSettlement
