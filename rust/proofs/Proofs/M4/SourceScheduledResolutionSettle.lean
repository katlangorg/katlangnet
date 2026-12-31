import Proofs.M4.SourceScheduledResolutionAfter
import Proofs.M4.SourceParserActions
import Proofs.M4.SourceScheduleResolve

/-! Settlement returns on every admitted program, and a clean settlement leaves
sound scopes and facts. Three facts about the parsed program and the counters
are still asked for. The last two concern a 32 bit target only. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceAdmission.SourceBranches
open SourceScheduledSettlement
open katlang_kernel.«structure».solve (Queue)

/-- The open targets of an ordered body are recorded places of its level,
except perhaps one. -/
def OpenTargets : Prop := ∀ l, Schedule.Input l → ∀ a old,
  katlang_kernel.begin l = .ok (a,old,l.root) → SourceReachedSettlement.Opened a.program a.scopes

/-- The first charge of the solver leaves room for the waits of agreement. -/
def NarrowRoom : Prop := ∀ l, Schedule.Input l → ∀ a old,
  katlang_kernel.begin l = .ok (a,old,l.root) →
  ∀ v, «structure».Facts.extend a.facts a.program a.scopes = .ok v → ∀ m x t q,
    budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m) →
    budget.Meter.allocate m x = .ok (true,t) → «structure».solve.Queue.new a.scopes = .ok q →
    SourceReachedSettlement.Narrow a.program a.scopes v t q

/-- On a 32 bit target at most six dots of an ordered level share a fallback. -/
def FallbackRoom : Prop := Usize.max = 4294967295 → ∀ l, Schedule.Input l → ∀ a old,
  katlang_kernel.begin l = .ok (a,old,l.root) → Shared a.program a.scopes

/-- The room for the waits is free on a 64 bit target. -/
theorem narrow_room (wide : Usize.max ≠ 4294967295) : NarrowRoom :=
  fun _ _ _ _ start _ _ _ _ _ _ admitted paid _ =>
    SourceReachedSettlement.narrow_wide wide start admitted paid

/-- So is the count of shared fallbacks. -/
theorem fallback_room (wide : Usize.max ≠ 4294967295) : FallbackRoom :=
  fun narrow => absurd narrow wide

/-- The loop of the solver and its end return. -/
theorem sweeps_of (actions : Expansion.ParserJobs.Actions) (targets : OpenTargets)
    (narrow : NarrowRoom) : Schedule.Sweeps := by
  intro l input a old start v extend n m x y t q fresh admitted levels places paid made _ part
    flags rows keys none
  obtain ⟨s,f,k,b,run,keep⟩ := SourceReachedSettlement.solver_finishes actions input start
    (targets l input a old start) extend fresh admitted levels places paid part flags rows keys
    none (narrow l input a old start v extend m _ t q admitted paid made)
  exact ⟨s,f,k,b,run,fun clean => by
    obtain ⟨u,h,c,_,call,_⟩ := keep clean
    exact ⟨_,call⟩⟩

/-- What holds between the solver and the end of a clean settlement. -/
private theorem after_clean (actions : Expansion.ParserJobs.Actions) (targets : OpenTargets)
    (narrow : NarrowRoom) (few : FallbackRoom) {l : Loaded} (input : Schedule.Input l)
    {a : Analysis} {old} (start : katlang_kernel.begin l = .ok (a,old,l.root))
    {v : «structure».Facts} (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    {s : scope.Scopes} {f : «structure».Facts} {k : «structure».solve.Layers} {b : budget.Meter}
    (run : «structure».solve.run a.program a.scopes v a.deferred.layers a.meter = .ok (s,f,k,b))
    (clean : b.failure = .none) :
    ∃ t u, «structure».order.Facts.order_inputs f a.program s = .ok (t,u) ∧
      Sorted a.program a.scopes l.prelude u t ∧
      ∃ w, «structure».deferred.Facts.opened_verdicts t a.program u = .ok w ∧
        Ground a.program w 302 := by
  have parted := solver_parts actions input start (targets l input a old start) extend
    (narrow l input a old start v extend) run clean
  obtain ⟨deep,stored⟩ := opening_deep actions input start
  have fit : Fitting a.program a.scopes := by
    obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
    cases Result.ok_injective (call.symm.trans start)
    have ledger := SourceReachedSettlement.Marks.input_ledger actions input
    have kept := SourceReachedSettlement.Marks.recorded first.owners
    rw [← (opened start).1] at ledger kept
    exact fitting ledger kept parted.small (fun small => few small l input a old start)
  obtain ⟨t,u,call,ok⟩ := inputs_ordered parted deep fit
  exact ⟨t,u,call,ok,verdicts_opened ok deep stored parted.room⟩

/-- The passes after the solver return. -/
theorem after_of (actions : Expansion.ParserJobs.Actions) (targets : OpenTargets)
    (narrow : NarrowRoom) (few : FallbackRoom) : Schedule.AfterSolver := by
  intro l input a old start v extend s f k b run clean
  obtain ⟨t,u,call,_,w,again,_⟩ :=
    after_clean actions targets narrow few input start extend run clean
  exact ⟨t,u,call,fun _ => ⟨w,again⟩⟩

/-- Settlement returns on every admitted program. -/
theorem settlement_of (targets : OpenTargets) (narrow : NarrowRoom) (few : FallbackRoom) :
    Schedule.Settlement :=
  fun _ input _ _ start => Schedule.settled Expansion.ParserJobs.source_parser_actions
    (sweeps_of Expansion.ParserJobs.source_parser_actions targets narrow)
    (after_of Expansion.ParserJobs.source_parser_actions targets narrow few) input start

/-- A clean settlement leaves sound scopes and facts. -/
theorem settled_state_of (targets : OpenTargets) (narrow : NarrowRoom) (few : FallbackRoom)
    {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} (state : Schedule.Settled l a s f k m)
    (clean : m.failure = none) : Ground a.program s 302 ∧ Held a.program f := by
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  unfold «structure».settle at call
  obtain ⟨v,extend,call⟩ := returned call
  obtain ⟨⟨s1,f1,k1,b⟩,run,call⟩ := returned call
  change (if core.option.Option.is_none b.failure then (do
    let (fresh,next) ← «structure».order.Facts.order_inputs f1 a.program s1
    let empty ← alloc.vec.Vec.is_empty next.regions
    if empty then .ok (next,fresh,k1,b)
    else do
      let z ← «structure».deferred.Facts.opened_verdicts fresh a.program next
      .ok (z,fresh,k1,b))
    else .ok (s1,f1,k1,b)) = Result.ok (s,f,k,m) at call
  split at call
  case isFalse failed =>
    cases Result.ok_injective call
    exact absurd (by simp [clean]) failed
  rename_i quiet
  obtain ⟨t,u,order,ok,w,opens,ground⟩ := after_clean
    Expansion.ParserJobs.source_parser_actions targets narrow few input start extend run
    (by simpa using quiet)
  obtain ⟨⟨_,_⟩,one,call⟩ := returned call
  cases Result.ok_injective (one.symm.trans order)
  obtain ⟨empty,_,call⟩ := returned call
  cases empty with
  | true =>
    cases Result.ok_injective call
    exact ⟨ok.ground,ok.held⟩
  | false =>
    obtain ⟨_,two,call⟩ := returned call
    cases Result.ok_injective (two.symm.trans opens)
    cases Result.ok_injective call
    exact ⟨ground,ok.held⟩

end RustM4.Configured.SourceScheduledResolution
