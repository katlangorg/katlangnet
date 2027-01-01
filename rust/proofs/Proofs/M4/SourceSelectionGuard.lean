import Proofs.M4.SourceClauseBegin

/-! A refused source operation cannot issue a request. Each entry checks
the same retained graph regardless of how many prior attempts failed. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel

private theorem initial_failure {a b : Analysis} {r : materialization.Request}
    (call : materialization.begin a r = .ok b) :
    b.meter.failure = entryStop a.deferred.policy ∧ b.scopes = a.scopes := by
  rw [materialization.begin,budget.Size.none] at call
  obtain ⟨_,_,call⟩ := returned call
  rw [bind_ok] at call
  obtain ⟨m,sized,call⟩ := returned call
  obtain ⟨k,cap,same,_,_⟩ := source_cap m
  rw [cap,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call
    exact ⟨same.trans (empty_size sized),rfl⟩
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨same.trans (empty_size sized),rfl⟩

def limitReport : reports.Notice := ⟨.Analysis,none,.StaticLimit,.Error⟩

private theorem recorded {a : Analysis} {cap : Nat}
    (fresh : Reporting.Summary a.reports [] [] cap) :
    ∃ t, reports.Reports.error a.reports .Analysis none .StaticLimit = .ok t ∧
      Reporting.Summary t [] [limitReport] cap := by
  obtain ⟨t,run,final⟩ := Reporting.record a.reports [] [] cap limitReport fresh
    (by have := RustM3.Driver.platform; simp; omega)
  exact ⟨t,run,final⟩

/-- Selection leaves the waiting clause, all graph tables and the request
history in place. The modules record only the three cleared outcome flags.
A fresh sink holds either the resource error or no report on cancellation. -/
def Refused (a b : Analysis) (r : materialization.Request) : Prop :=
  b.program = a.program ∧ b.deferred = a.deferred ∧ b.facts = a.facts ∧
  b.scopes = a.scopes ∧ b.clause = some r.item.body ∧ b.admission = none ∧
  b.modules = {a.modules with missing := false, cancelled := false, published := false} ∧
  b.meter.failure = (entryStop a.deferred.policy).orElse (fun _ => some .Source) ∧
  Reporting.Summary b.reports [] (if (entryStop a.deferred.policy).isSome then [] else [limitReport])
    a.document.diagnostics.capacity.val

theorem source_selection_excess (a : Analysis) (r : materialization.Request)
    (table : modules.source.Inputs) (uncached : r.item.refused = none)
    (large : ¬Fits a.program a.deferred.policy) :
    ∃ b, materialization.select a r table = .ok b ∧ Refused a b r := by
  obtain ⟨z,start,origin,program,modules,deferred,facts,sink,_,_⟩ := Clauses.source_clause_begin a r
  obtain ⟨over,test,eq⟩ := source_guard z.program z.deferred.policy
  have yes : over = true := by
    rw [program,deferred] at eq
    exact Bool.eq_true_of_not_eq_false (fun h => large (eq.mp h))
  obtain ⟨first,scopes⟩ := initial_failure start
  rw [materialization.select,start,bind_ok,uncached,test,bind_ok,yes,ite_eq_left rfl]
  unfold Refused
  have allowed : entryStop a.deferred.policy = none ∨
      entryStop a.deferred.policy = some .Cancelled := by
    unfold entryStop
    split <;> simp
    omega
  rcases allowed with free|cancel
  · obtain ⟨t,run,history⟩ := recorded (a := z) sink
    rw [free] at first
    simp only [budget.Meter.stop,first,core.option.Option.is_none,Option.isNone_none,↓reduceIte,bind_ok,
      check_limits,run,free]
    refine ⟨_,rfl,?_,?_,?_,?_,?_,?_,?_,rfl,?_⟩
    · exact program
    · exact deferred
    · exact facts
    · exact scopes
    · exact origin.2.1
    · exact origin.2.2
    · rw [modules]
    exact history
  rw [cancel] at first
  simp only [budget.Meter.stop,first,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
    bind_ok,check_limits,cancel]
  refine ⟨_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact program
  · exact deferred
  · exact facts
  · exact scopes
  · exact origin.2.1
  · exact origin.2.2
  · rw [modules]
  · exact first
  exact sink

theorem Refused.request {a b : Analysis} {r : materialization.Request}
    (same : Refused a b r) (body : graph.Instance) :
    Clauses.request b body = Clauses.request a body := by
  obtain ⟨_,deferred,_,scopes,_,_,modules,_⟩ := same
  unfold Clauses.request
  rw [deferred,scopes,modules]
  rfl

/-- Every failed call reestablishes both premises for the next public
call. The choice of table cannot affect the result. -/
theorem source_clause_excess (a : Analysis) (body : graph.Instance) (table : modules.source.Inputs)
    {r : materialization.Request} (waiting : Clauses.request a body = some r)
    (uncached : r.item.refused = none) (large : ¬Fits a.program a.deferred.policy) :
    ∃ b, materialization.select_clause a body table = .ok (some b) ∧ Refused a b r ∧
      Clauses.request b body = some r ∧ ¬Fits b.program b.deferred.policy := by
  obtain ⟨b,run,same⟩ := source_selection_excess a r table uncached large
  refine ⟨b,?_,same,(same.request body).trans waiting,?_⟩
  · rw [Clauses.plain,waiting]
    simp only [run,bind_ok]
  rw [same.1,same.2.1]
  exact large

/-- After a refusal the very same bound fails again. No hypothesis about the
next grant table or the number of earlier failed selections is required. -/
theorem Refused.again {a b : Analysis} {r : materialization.Request}
    (same : Refused a b r) (table : modules.source.Inputs)
    (uncached : r.item.refused = none) (large : ¬Fits a.program a.deferred.policy) :
    ∃ z, materialization.select b r table = .ok z ∧ Refused b z r :=
  source_selection_excess b r table uncached (by rw [same.1,same.2.1]; exact large)

theorem source_selection_cached (a : Analysis) (r : materialization.Request)
    (table : modules.source.Inputs) {v} (cached : r.item.refused = some v) :
    ∃ b, materialization.select a r table = .ok b ∧ b.program = a.program ∧
      b.deferred = a.deferred ∧ b.admission = some v ∧
      b.modules = {a.modules with published := true} := by
  obtain ⟨z,start,_,program,modules,deferred,_,_⟩ := Clauses.source_clause_begin a r
  rw [materialization.select,start,bind_ok,cached]
  exact ⟨_,rfl,program,deferred,rfl,by rw [modules]⟩

/-- Growth while copying or loading is checked before resuming the scopes. -/
theorem source_compile_excess (a : Analysis) (item : modules.source.PendingBody) (place : scope.Clause)
    (large : ¬Fits a.program a.deferred.policy) (clean : a.meter.failure = none)
    {cap : Nat} (sink : Reporting.Summary a.reports [] [] cap) :
    ∃ t, materialization.compile a item place = .ok
        {a with reports := t, meter := {a.meter with failure := some .Source}} ∧
      Reporting.Summary t [] [limitReport] cap := by
  obtain ⟨over,test,eq⟩ := source_guard a.program a.deferred.policy
  have yes : over = true := Bool.eq_true_of_not_eq_false (fun h => large (eq.mp h))
  obtain ⟨t,run,history⟩ := recorded (a := a) sink
  refine ⟨t,?_,history⟩
  simp only [materialization.compile,test,yes,bind_ok,↓reduceIte,budget.Meter.stop,clean,
    core.option.Option.is_none,Option.isNone_none,check_limits,run]

end RustM4.Configured.SourceGraphRoom
