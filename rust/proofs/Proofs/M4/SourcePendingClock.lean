import Proofs.M4.Applied
import Proofs.M4.NoticeEnding
import Proofs.M4.SourceReportCapacity

/-! The auxiliary pending-clause walk returns both a table and an
operation meter. Its own clock does not consume any ticks of the
operation. A failure is propagated before the first task of the
regular read check. A program with no pending regions skips this
walk and uses an empty table whose complete field is false. -/

namespace RustM4.Configured.PendingClock

open Aeneas.Std katlang_kernel RustM3.Projection

variable {g : graph.Graph} {around : signature.roles.References}
  {e : exposure.Exposure} {v : signature.Selection} {m t : budget.Meter}
  {q : exposure.clause.Reads} {i : graph.Instance}

/-- The exact final propagation call determines the result, including
the stop placed in an otherwise clear operation clock. -/
theorem source_pending_clock (call : exposure.clause.read g around e v m = .ok (q,t)) :
    ∃ before last, exposure.clause.Clause.propagate before = .ok last ∧
      q.changes = last.changes ∧ q.pieces = last.pieces ∧
      q.complete = last.paths.clock.failure.isNone ∧
      t = {m with failure := m.failure.orElse (fun _ => last.paths.clock.failure)} := by
  rw [exposure.clause.read] at call
  iterate 12 obtain ⟨_,_,call⟩ := returned call
  obtain ⟨before,_,call⟩ := returned call
  obtain ⟨last,prop,call⟩ := returned call
  refine ⟨before,last,prop,?_⟩
  cases done : last.paths.clock.failure <;> cases prior : m.failure <;>
    simp [done,budget.Meter.stop,prior,core.option.Option.is_none] at call <;>
    obtain ⟨rfl,rfl⟩ := call <;> simp <;> rw [← prior]

/-- Earlier failures are sticky and an incomplete table never returns
a clear operation meter. The operation retains all of its counters. -/
theorem source_pending_complete (call : exposure.clause.read g around e v m = .ok (q,t)) :
    t = {m with failure := t.failure} ∧
    (m.failure ≠ none → t = m) ∧
    (q.complete = true → t = m) ∧
    (t.failure = none ↔ m.failure = none ∧ q.complete = true) := by
  obtain ⟨_,last,_,_,_,good,rfl⟩ := source_pending_clock call
  rw [good]
  cases prior : m.failure <;> cases last.paths.clock.failure <;> simp <;> rw [← prior]

private theorem walk_stop {w : exposure.checks.Walk} {paths : exposure.crossing.Crossings}
    {xs} (bad : w.paths.clock.failure ≠ none)
    (call : exposure.checks.Exposure.check_loop e.complete e.members e.provisional e.rows e.levels
      e.solved g around.scopes.levels around.scopes.order around.scopes.earlier around.scopes.start
      around.scopes.regions around.scopes.unused around.scopes.sites around.scopes.properties
      around.scopes.captures around.scopes.inferred around.scopes.excluded around.scopes.indexed
      around.scopes.module_reads around.facts around.map w = .ok (xs,paths)) :
    xs = w.denied ∧ paths.clock.failure = w.paths.clock.failure := by
  rw [exposure.checks.Exposure.check_loop] at call
  obtain ⟨⟨task,_⟩,_,call⟩ := returned call
  cases task with
  | none => cases Result.ok_injective call; exact ⟨rfl,rfl⟩
  | some =>
    obtain ⟨⟨paid,u⟩,bill,call⟩ := returned call
    obtain ⟨ok,kept⟩ := Applied.failed bill
    have same := kept bad
    have off : paid = false := by
      rw [ok,same]
      cases result : w.paths.clock.failure with
      | none => exact (bad result).elim
      | some => rfl
    rw [off] at call
    cases Result.ok_injective call
    exact ⟨rfl,same⟩

/-- With pending regions the outer check uses the returned clock,
including its very first stop, even if a later charge would cancel. -/
theorem source_pending_check {xs u} (pending : around.scopes.regions.val ≠ [])
    (call : exposure.checks.Exposure.check e g around v i m = .ok (xs,u)) :
    ∃ q t, exposure.clause.read g around e v m = .ok (q,t) ∧
      (t.failure ≠ none → xs.val = [] ∧ u.failure = t.failure) := by
  have present : alloc.vec.Vec.is_empty around.scopes.regions = .ok false := by
    simp [alloc.vec.Vec.is_empty,pending]
  rw [exposure.checks.Exposure.check,present,bind_ok,ite_eq_right Bool.false_ne_true] at call
  obtain ⟨⟨t,q⟩,clause,call⟩ := returned call
  obtain ⟨⟨r,s⟩,read,clause⟩ := returned clause
  obtain ⟨ht,hq⟩ := Prod.mk.inj (Result.ok_injective clause)
  subst t q
  refine ⟨_,_,read,fun bad => ?_⟩
  iterate 5 obtain ⟨_,_,call⟩ := returned call
  obtain ⟨x,make,call⟩ := returned call
  obtain ⟨p,_,call⟩ := returned call
  obtain ⟨⟨ys,y⟩,walk,call⟩ := returned call
  obtain ⟨hx,hu⟩ := Prod.mk.inj (Result.ok_injective call)
  subst xs u
  have clock : x.clock = s := by
    unfold exposure.crossing.Crossings.new at make
    iterate 2 obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    rfl
  obtain ⟨eq,stop⟩ := walk_stop (e := e) (around := around)
    (by change x.clock.failure ≠ none; rwa [clock]) walk
  rw [eq]
  exact ⟨rfl,stop.trans (congrArg budget.Meter.failure clock)⟩

/-- Only the success of the real pending walk can justify eligibility.
In particular, a full diagnostic sink cannot turn exhaustion into an
admission. -/
theorem source_pending_admission {a b : Analysis} (pending : a.scopes.regions.val ≠ [])
    (check : check_reads a i = .ok b) :
    ∃ q t, exposure.clause.read a.program ⟨a.scopes,a.facts,a.map⟩ a.exposure a.selection
      a.meter = .ok (q,t) ∧
      (a.meter.failure ≠ none → b.meter.failure = a.meter.failure) ∧
      (b.meter.failure = none → q.complete = true) ∧
      (q.complete = false → b.meter.failure = t.failure ∧ eligible b = .ok false ∧
        publish b = .ok {b with modules := {b.modules with published := false}}) := by
  rw [check_reads] at check
  obtain ⟨⟨xs,u⟩,call,check⟩ := returned check
  have out : b.meter = u := by
    obtain ⟨_,_,check⟩ := returned check
    split at check
    · obtain ⟨_,_,check⟩ := returned check
      cases Result.ok_injective check
      rfl
    cases Result.ok_injective check
    rfl
  obtain ⟨reads,k,read,hold⟩ := source_pending_check
    (around := ⟨a.scopes,a.facts,a.map⟩) pending call
  obtain ⟨_,first,_,clear⟩ := source_pending_complete read
  have stop (bad : k.failure ≠ none) : b.meter.failure = k.failure := by
    rw [out]
    exact (hold bad).2
  refine ⟨_,_,read,fun bad => ?_,fun clean => ?_,fun off => ?_⟩
  · have eq := first bad
    exact (stop (by rwa [eq])).trans (congrArg budget.Meter.failure eq)
  · have h : k.failure = none := by
      by_contra bad
      exact bad ((stop bad).symm.trans clean)
    exact (clear.mp h).2
  have bad : k.failure ≠ none := fun h => Bool.false_ne_true (off.symm.trans (clear.mp h).2)
  obtain ⟨flag,run,test⟩ := Route.decision b
  have no : flag = false := Bool.eq_false_iff.mpr fun h =>
    bad ((stop bad).symm.trans (test.mp h).2.2.2.2.1)
  rw [no] at run
  exact ⟨stop bad,run,by rw [publish,run,bind_ok,ite_eq_right Bool.false_ne_true]⟩

/-- The limit reporter is total at every capacity, including zero.
It never clears a failure to make the program eligible. -/
theorem source_pending_limit {a b : Analysis} (pending : a.scopes.regions.val ≠ [])
    (read : exposure.clause.read a.program ⟨a.scopes,a.facts,a.map⟩ a.exposure a.selection
      a.meter = .ok (q,t)) (incomplete : q.complete = false)
    (check : check_reads a i = .ok b) :
    ∃ z, check_limits b = .ok z ∧ z.meter.failure = t.failure ∧ t.failure ≠ none ∧
      Reporting.Writes b.reports z.reports (Reporting.limited t.failure) ∧
      eligible z = .ok false ∧
      publish z = .ok {z with modules := {z.modules with published := false}} := by
  obtain ⟨table,clock,other,_,_,guard⟩ := source_pending_admission pending check
  have pair := Prod.mk.inj (Result.ok_injective (other.symm.trans read))
  rw [pair.1,pair.2] at guard
  have stopped := (guard incomplete).1
  have bad : t.failure ≠ none := fun h =>
    Bool.false_ne_true (incomplete.symm.trans ((source_pending_complete read).2.2.2.mp h).2)
  obtain ⟨z,run,same⟩ : ∃ z, check_limits b = .ok z ∧ z.meter = b.meter := by
    rw [check_limits]
    cases hit : b.meter.failure with
    | none => exact (bad (stopped.symm.trans hit)).elim
    | some why =>
      cases why <;> dsimp only
      all_goals try first
        | exact ⟨_,rfl,rfl⟩
        | (obtain ⟨r,issue⟩ := report b.reports .Analysis none .StaticLimit .Error
           rw [reports.Reports.error,issue,bind_ok]
           exact ⟨_,rfl,rfl⟩)
      next id =>
        obtain ⟨r,issue⟩ := report b.reports .Analysis none (.Unconfirmed id) .Error
        rw [reports.Reports.error,issue,bind_ok]
        exact ⟨_,rfl,rfl⟩
  have fail : z.meter.failure = t.failure := by rw [same,stopped]
  have written := Reporting.limits run
  rw [fail] at written
  obtain ⟨flag,ans,test⟩ := Route.decision z
  have no : flag = false := Bool.eq_false_iff.mpr fun h =>
    bad (fail.symm.trans (test.mp h).2.2.2.2.1)
  rw [no] at ans
  refine ⟨z,run,fail,bad,written,ans,?_⟩
  rw [publish,ans,bind_ok,ite_eq_right Bool.false_ne_true]

end RustM4.Configured.PendingClock
