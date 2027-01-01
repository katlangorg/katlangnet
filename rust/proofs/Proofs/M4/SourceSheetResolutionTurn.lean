import Proofs.M4.SourceSheetResolutionQueue
import Proofs.M4.SourceFinalPlansStart
import Proofs.M4.SourceFinalPlansCompleted
import Proofs.M4.IdleSelection

/-! No deferred regions means one selection turn. Locate its actual
survey and unit, then follow the recorded interval through replay. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open Configured.Idle (singleton recorded Range)

variable {o : Opening}

/-- The selection between equation generation and replay. -/
structure Survey (q : Picked o) where
  first : signature.Selection
  before : graph.Graph
  meter : budget.Meter
  result : signature.Selection
  after : graph.Graph
  clock : budget.Meter
  clear : clock.failure = none
  entered : ∃ start system,
    signature.Selection.reopen o.s.selection q.h = .ok start ∧
    signature.equations.System.analyze start.system q.h q.u q.f q.a = .ok (system,before,meter) ∧
    signature.Selection.prepare {start with system} = .ok first ∧ meter.failure = none
  select : signature.select.Selection.select first before q.u q.f q.map meter =
    .ok (result,after,clock)

def Replayed {q : Picked o} (p : Survey q) :=
  ∃ x, signature.prepare_rewrite p.after q.u q.f q.map p.result p.clock = .ok (q.k,x,q.b) ∧
    q.sel = {x with finished := true}

theorem Picked.survey (q : Picked o) (ready : q.f.settled = true)
    (first : q.a.failure = none) (last : q.b.failure = none) :
    ∃ p : Survey q, Lifting.blocked p.result 0#usize = false → Replayed p := by
  have run := q.choose
  rw [signature.complete] at run
  obtain ⟨start,reopen,run⟩ := returned run
  simp only [ready,first,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte] at run
  obtain ⟨⟨system,before,meter⟩,analyze,run⟩ := returned run
  obtain ⟨initial,prepare,run⟩ := returned run
  obtain ⟨⟨g,x,b⟩,select,run⟩ := returned run
  have eq := Result.ok_injective run
  obtain ⟨programEq,sel,clock⟩ := (show g = q.k ∧
      {x with finished := core.option.Option.is_none b.failure} = q.sel ∧ b = q.b from by
    simpa only [Prod.mk.injEq] using eq)
  rw [clock,last] at sel
  rw [programEq,clock] at select
  split at select
  case isFalse bad =>
    have h := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective select)).2).2
    simp [h,last] at bad
  next ok =>
  have clear : meter.failure = none := by simpa using ok
  obtain ⟨⟨result,after,t⟩,call,select⟩ := returned select
  obtain ⟨refused,check,select⟩ := returned select
  rw [Lifting.refusal_range] at check
  cases Result.ok_injective check
  have free : t.failure = none := by
    split at select
    · rw [(Prod.mk.inj (Prod.mk.inj (Result.ok_injective select)).2).2,last]
    split at select
    · next yes => simpa using yes
    rw [(Prod.mk.inj (Prod.mk.inj (Result.ok_injective select)).2).2,last]
  refine ⟨⟨initial,before,meter,result,after,t,free,⟨start,system,reopen,analyze,prepare,clear⟩,call⟩,
    fun allowed => ?_⟩
  change Lifting.blocked result 0#usize = false at allowed
  simp only [allowed,Bool.false_eq_true,↓reduceIte,free,core.option.Option.is_none,
    Option.isNone_none] at select
  exact ⟨x,select,sel.symm⟩

theorem Picked.plans (q : Picked o) (done : q.sel.finished = true)
    (accepted : Lifting.blocked q.sel 0#usize = false) :
    Configured.SourceFinalPlans.Lifted q.sel q.k q.u := by
  open Configured.SourceFinalPlans in
    exact source_lifted o.start.fields.choices
      ((settle_start q.settle).trans (build_start o.start.fields.scope)) q.choose done accepted

variable {q : Picked o}

/-- The actual return immediately before recording turn zero. -/
structure Turn (p : Survey q) where
  start : signature.Selection
  result : signature.Selection
  context : ∃ amount meter state ranges set keys seen charged entered after,
    budget.scale (core.num.Usize.saturating_sub (alloc.vec.Vec.len p.first.system.equations)
      p.first.system.earlier) 8#usize = .ok amount ∧
    budget.Meter.allocate p.meter amount = .ok (true,meter) ∧
    signature.rounds.Reading.new p.first.system = .ok state ∧
    signature.select.Selection.select_loop0 ⟨alloc.vec.Vec.deref p.first.system.units,0⟩
      p.first.ranges = .ok ranges ∧ start = {p.first with ranges} ∧
    start.system.units.val[(0#usize : Usize).val]? = some set ∧
    signature.select.copy (alloc.vec.Vec.deref set) = .ok keys ∧
    signature.equations.Selection.survey start p.before q.u q.f q.map (alloc.vec.Vec.deref keys)
      meter = .ok (seen,charged) ∧
    (if p.first.system.earlier != 0#usize then signature.select.Selection.boundaries seen q.u
      (alloc.vec.Vec.deref keys) 0#usize else .ok seen) = .ok entered ∧
    signature.select.Selection.unit entered p.before q.u state (alloc.vec.Vec.deref keys)
      charged = .ok (result,p.after,after,p.clock)

/-- Local obligations on the turn. Compare the refusal list at the
start and end and check the initial position of the range cursor. -/
def Unchanged {p : Survey q} (t : Turn p) : Prop :=
  t.result.ranges = singleton (none : Range) ∧ t.result.interrupted = none ∧
    t.start.refusals = alloc.vec.Vec.new _ ∧ t.result.refusals = t.start.refusals

private theorem nextTurn : core.num.Usize.saturating_add 0#usize 1#usize = 1#usize :=
  UScalar.eq_of_val_eq (by rw [RustM3.add_val _ _ (by have := RustM2.room; simp; omega)];simp)

private theorem issued {a : signature.Selection} {g : graph.Graph} {s : scope.Scopes}
    {f : «structure».Facts} {m : overlay.Map} {b : budget.Meter} {i} {st} :
    signature.select.Selection.select_loop1 a g s f m b i st (singleton 0#usize) 1#usize =
      .ok (a,g,b,st) := by
  rw [signature.select.Selection.select_loop1]
  simp [fetch,Configured.Idle.singleton]

theorem Survey.turn (p : Survey q) :
    ∃ t : Turn p, Unchanged t → p.result.ranges = recorded := by
  have run := p.select
  simp only [signature.select.Selection.select,lift,bind_ok] at run
  obtain ⟨amount,scale,run⟩ := returned run
  obtain ⟨⟨b,meter⟩,pay,run⟩ := returned run
  cases b
  · have eq := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).2
    exact (allocated pay (by rw [eq,p.clear])).elim
  simp only [core.slice.Slice.iter,bind_ok,Configured.Idle.order q.toSettled.order.2.1] at run
  obtain ⟨state,init,run⟩ := returned run
  obtain ⟨ranges,count,run⟩ := returned run
  obtain ⟨⟨a,g,k,w⟩,loop,run⟩ := returned run
  obtain ⟨endAt,last⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨graphEq,clock⟩ := Prod.mk.inj last
  rw [graphEq,clock] at loop
  rw [signature.select.Selection.select_loop1] at loop
  simp only [fetch,bind_ok,deref_val] at loop
  rw [show (singleton 0#usize).val[(0#usize : Usize).val]? = some 0#usize from rfl] at loop
  simp only at loop
  split at loop
  · simp at loop
  next set get =>
  obtain ⟨keys,copy,loop⟩ := returned loop
  obtain ⟨⟨seen,charged⟩,survey,loop⟩ := returned loop
  obtain ⟨entered,boundary,loop⟩ := returned loop
  obtain ⟨⟨result,h,after,t⟩,unit,loop⟩ := returned loop
  obtain ⟨⟨go,conclusion⟩,save,loop⟩ := returned loop
  have endTurn : h = p.after ∧ t = p.clock ∧
      (t.failure = none → conclusion = a) := by
    cases go
    · simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at loop
      split at loop
      · next failed =>
        obtain ⟨_,_,loop⟩ := returned loop
        obtain ⟨_,r⟩ := Prod.mk.inj (Result.ok_injective loop)
        exact ⟨(Prod.mk.inj r).1,(Prod.mk.inj (Prod.mk.inj r).2).1,
          fun ok => by simp [ok] at failed⟩
      replace loop := Result.ok_injective loop
      simp only [Prod.mk.injEq] at loop
      exact ⟨loop.2.1,loop.2.2.1,fun _ => loop.1⟩
    simp only [uncurry_apply_pair,↓reduceIte,lift,bind_ok,nextTurn,issued] at loop
    replace loop := Result.ok_injective loop
    simp only [Prod.mk.injEq] at loop
    exact ⟨loop.2.1,loop.2.2.1,fun _ => loop.1⟩
  have clear := (congrArg budget.Meter.failure endTurn.2.1).trans p.clear
  rw [endTurn.1,endTurn.2.1] at unit
  let turn : Turn p := ⟨{p.first with ranges},result,amount,meter,state,ranges,set,keys,seen,charged,
    entered,after,scale,pay,init,count,rfl,get,copy,survey,by simpa using boundary,unit⟩
  refine ⟨turn,fun unchanged => ?_⟩
  obtain ⟨vacant,no,none_,same⟩ := unchanged
  have receipt := Configured.Idle.record_turn vacant no (same.trans none_)
  have nil : alloc.vec.Vec.len p.first.refusals = 0#usize := by
    change p.first.refusals = alloc.vec.Vec.new _ at none_
    rw [none_]; rfl
  rw [clear,nil] at save
  have written := (Prod.mk.inj (Result.ok_injective (save.symm.trans receipt))).2
  rw [←endAt,←endTurn.2.2 clear,written]

/-- No selected answer is supplied. The remaining obligation for
the sole unit concerns its additions to the refusal list. -/
def UnitTables : Prop :=
  ∀ {o : Opening} (q : Picked o), Share o q.b 1 → Answers q.toSettled →
    ∀ p : Survey q, ∀ t : Turn p, Unchanged t

/-- All edits to pattern contents use fresh lists, and the interval
recorded before replay survives it. -/
def ReplayTables : Prop :=
  ∀ {o : Opening} (q : Picked o), Share o q.b 1 → Answers q.toSettled →
    ∀ p : Survey q, p.result.ranges = recorded → Replayed p →
      q.sel.ranges = p.result.ranges ∧ Extra q.h q.k ∧ q.h.patterns.val <+: q.k.patterns.val

private theorem allows {c : signature.Selection} (has : c.ranges = recorded) :
    Lifting.blocked c 0#usize = false := by
  have at_ : c.ranges.val[(0#usize : Usize).val]? = some (some (0#usize,0#usize,0#usize)) :=
    by rw [has]; rfl
  rw [Lifting.blocked,at_]
  simp

theorem Picked.selected (unit : UnitTables) (replay : ReplayTables) (q : Picked o)
    (ready : q.f.settled = true) (first : q.a.failure = none) (room : Share o q.b 1)
    (answers : Answers q.toSettled) :
    q.sel.finished = true ∧ Lifting.blocked q.sel 0#usize = false ∧
      Configured.SourceFinalPlans.Lifted q.sel q.k q.u ∧ Extra q.h q.k ∧
      q.h.patterns.val <+: q.k.patterns.val := by
  have done := q.finished ready first room.clear
  obtain ⟨p,again⟩ := q.survey ready first room.clear
  obtain ⟨t,record⟩ := p.turn
  have interval := record (unit q room answers p t)
  obtain ⟨same,storage⟩ := replay q room answers p interval (again (allows interval))
  have accepted := allows (same.trans interval)
  exact ⟨done,accepted,q.plans done accepted,storage⟩

end RustM4.Sheet.SourceSheetResolution
