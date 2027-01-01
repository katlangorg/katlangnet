import Proofs.M4.SourceSelectionGuard
import Proofs.M4.SourceReportCapacity
import Proofs.M4.SourceClauseCheckpoint
import Proofs.M4.SourceClauseRefund

/-! A load failure prevents compilation. A clean load that crossed either
limit reaches the second guard. Neither path enters the copied scope.
Refund and withdrawal therefore do not copy any further graph records. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel modules.source RustM2 RustM3.Projection Clauses

def Clear (z : Analysis) : Prop :=
  z.reports.errors = 0#usize ∧ z.provisional = false ∧ z.meter.failure = none

/-- Keep the loader's result on failure. Only a clear load can be the
first to report an excess at the second test, even with no room to
display that diagnostic. -/
def Stopped (z b : Analysis) : Prop :=
  (Clear z → reports.Reports.error z.reports .Analysis none .StaticLimit = .ok b.reports ∧
    b.meter = {z.meter with failure := some .Source}) ∧
  (¬Clear z → b.reports = z.reports ∧ b.meter = z.meter)

def afterLoad (z : Analysis) (item : PendingBody) (place : scope.Clause) : Result Analysis :=
  if z.reports.errors = 0#usize then
    if z.provisional then Result.ok z else
    if core.option.Option.is_none z.meter.failure then
      materialization.compile z item place else Result.ok z
  else Result.ok z

theorem source_load_stop (z : Analysis) (item : PendingBody) (place : scope.Clause)
    (limit : Clear z → ¬Fits z.program z.deferred.policy) :
    ∃ b, afterLoad z item place = .ok b ∧ ¬Eligible b ∧ Stopped z b ∧
      b = {z with reports := b.reports, meter := b.meter} := by
  by_cases clear : Clear z
  · obtain ⟨over,test,eq⟩ := source_guard z.program z.deferred.policy
    have large : over = true := Bool.eq_true_of_not_eq_false (fun h => limit clear (eq.mp h))
    obtain ⟨t,put⟩ := report z.reports .Analysis none .StaticLimit .Error
    refine ⟨{z with reports := t, meter := {z.meter with failure := some .Source}},?_,?_,
      ⟨fun _ => ⟨put,rfl⟩,fun h => (h clear).elim⟩,rfl⟩
    · simp [afterLoad,clear.1,clear.2.1,clear.2.2,core.option.Option.is_none,materialization.compile,
        test,large,budget.Meter.stop,check_limits,reports.Reports.error,put]
    intro ready
    cases ready.2.2.2.2.1
  refine ⟨z,?_,fun ok => clear ⟨UScalar.eq_of_val_eq ok.2.2.1,ok.2.1,ok.2.2.2.2.1⟩,
    ⟨fun h => (clear h).elim,fun _ => ⟨rfl,rfl⟩⟩,rfl⟩
  unfold afterLoad
  by_cases ok : z.reports.errors = 0#usize
  · cases h : z.provisional <;> cases f : z.meter.failure <;>
      first | exact (clear ⟨ok,h,f⟩).elim | simp [ok,core.option.Option.is_none]
  simp [ok]

private theorem discard (m : Modules) (mark : Attempt) :
    ∃ n k, Modules.refund {m with published := false} mark = .ok n ∧
      Modules.forget n mark = .ok k ∧ k.requests = m.requests ∧ k.published = false ∧
      ∀ xs : List PendingBody, xs <+: m.deferred.val → mark.deferred.val = xs.length →
        xs <+: k.deferred.val := by
  obtain ⟨n,refundCall,refundEq,_⟩ := refund {m with published := false} mark
  obtain ⟨k,_,forgetCall,_,forgetEq,entries⟩ := forget n mark
  have req : k.requests = m.requests := by rw [forgetEq,refundEq]
  have pub : k.published = false := by rw [forgetEq,refundEq]
  refine ⟨n,k,refundCall,forgetCall,req,pub,?_⟩
  intro xs prior boundary
  have keep : n.deferred = m.deferred := by rw [refundEq]
  obtain ⟨ys,parts⟩ := prior
  rw [entries,keep,boundary,← parts]
  simp

/-- What the caller observes on a failed or excessive load before the
fresh body has been entered. The graph at the end of loading includes
all earlier additions, including any from an unsuccessful request. -/
structure Withdrawn (first z b : Analysis) : Prop where
  program : b.program = z.program
  deferred : b.deferred = z.deferred
  scopes : b.scopes = z.scopes
  requests : b.modules.requests = z.modules.requests
  noPublish : b.modules.published = false
  noApproval : b.admission = none
  kept : first.modules.deferred.val <+: z.modules.deferred.val →
    first.modules.deferred.val <+: b.modules.deferred.val
  outcome : Stopped z b

theorem source_selection_exit {a first d z : Analysis} {r : materialization.Request}
    {item : PendingBody} {table : Inputs}
    (start : materialization.begin a r = .ok first)
    (fresh : r.item.refused = none) (room : Fits first.program first.deferred.policy)
    (copy : materialization.copied first r.item = .ok (item,d))
    (load : materialization.load d r item table = .ok z)
    (unused : z.scopes.levels.val.length ≤ item.body.val)
    (limit : Clear z → ¬Fits z.program z.deferred.policy) :
    ∃ b, materialization.select a r table = .ok b ∧ Withdrawn first z b := by
  have origin := loaded (copied (started start) copy) load
  obtain ⟨over,test,eq⟩ := source_guard first.program first.deferred.policy
  rw [eq.mpr room] at test
  obtain ⟨y,step,stop,result,frame⟩ := source_load_stop z item r.place limit
  have no : y.admission = none := (congrArg Analysis.admission frame).trans origin.2.2
  have scopeEq : y.scopes = z.scopes := by rw [frame]
  have modEq : y.modules = z.modules := by rw [frame]
  have below : scope.Scopes.entered y.scopes item.body = .ok false := by
    rw [scopeEq,scope.Scopes.entered,fetch,deref_val,bind_ok,List.getElem?_eq_none unused]
  obtain ⟨b,decision,ready⟩ := Route.decision y
  have off : b = false := Bool.eq_false_iff.mpr (fun h => stop (ready.mp h))
  rw [off] at decision
  let mark := checkpoint first.modules r.item.owner
  obtain ⟨n,k,refundCall,forgetCall,req,pub,kept⟩ := discard y.modules mark
  refine ⟨{y with
    facts := {y.facts with spreads := first.facts.spreads}
    modules := k, admission := none, exposure := {y.exposure with complete := false}},?_,
    by rw [frame],by rw [frame],scopeEq,
    req.trans (congrArg Modules.requests modEq),pub,rfl,?_,result⟩
  · unfold afterLoad at step
    unfold mark at refundCall forgetCall
    rw [materialization.select,start,bind_ok,fresh,test,bind_ok,ite_eq_right Bool.false_ne_true,
      attempt,bind_ok,copy,bind_ok,uncurry_apply_pair,load,bind_ok,step,bind_ok,decision,bind_ok]
    simp only [Bool.false_eq_true,↓reduceIte,refundCall,bind_ok,uncurry_apply_pair,no,
      materialization.withdraw,forgetCall,below]
  intro before
  exact kept _ (by rw [modEq]; exact before) (by simp [mark,checkpoint])

/-- The first matching item stays first when the loader appends other
requests. The source of its diagnostic location is looked up afresh. -/
theorem request_after_append {a b : Analysis} {body : graph.Instance}
    {r : materialization.Request}
    (waiting : request a body = some r) (same : b.deferred.admitted = a.deferred.admitted)
    (scopeEq : b.scopes = a.scopes) (kept : a.modules.deferred.val <+: b.modules.deferred.val) :
    ∃ q, request b body = some q ∧ q.item = r.item := by
  obtain ⟨suffix,parts⟩ := kept
  unfold request at waiting ⊢
  rw [same,scopeEq,← parts]
  cases live : a.deferred.admitted with
  | false => simp [live] at waiting
  | true =>
    simp only [live,↓reduceIte] at waiting
    simp only [↓reduceIte]
    cases level : a.scopes.levels.val[body.val]? with
    | none => simp [level] at waiting
    | some l =>
      simp only [level] at waiting
      dsimp only
      by_cases empty : l.serial = 0#usize
      · simp [empty] at waiting
      rw [ite_eq_right empty] at waiting ⊢
      cases k : l.ingress with
      | none => simp [k] at waiting
      | some ingress =>
        cases ingress <;> simp only [k] at waiting <;> try contradiction
        dsimp only
        unfold find at waiting ⊢
        obtain ⟨entry,hit,rfl⟩ := Option.map_eq_some_iff.mp waiting
        rw [List.find?_append,hit]
        exact ⟨_,rfl,rfl⟩

/-- The next public call is refused before it can even start a module
attempt. This applies when the first load itself failed after crossing
the bound, as well as when the second guard reported the limit. -/
theorem Withdrawn.retry {a first z b : Analysis} {body : graph.Instance}
    {r : materialization.Request} (exit : Withdrawn first z b)
    (waiting : request a body = some r) (fresh : r.item.refused = none)
    (start : materialization.begin a r = .ok first)
    (entries : a.modules.deferred.val <+: z.modules.deferred.val)
    (live : z.deferred.admitted = a.deferred.admitted) (scopeEq : z.scopes = a.scopes)
    (large : ¬Fits z.program z.deferred.policy) (next : Inputs) :
    ∃ q c, request b body = some q ∧ q.item = r.item ∧
      materialization.select_clause b body next = .ok (some c) ∧ Refused b c q ∧
      request c body = some q ∧ ¬Fits c.program c.deferred.policy := by
  obtain ⟨f,call,_,_,mods,_⟩ := source_clause_begin a r
  have ident := Result.ok_injective (start.symm.trans call)
  subst f
  have kept : a.modules.deferred.val <+: b.modules.deferred.val := by
    rw [← mods]
    exact exit.kept (by rw [mods]; exact entries)
  obtain ⟨q,req,item⟩ := request_after_append (b := b) waiting
    (by rw [exit.deferred,live]) (exit.scopes.trans scopeEq) kept
  obtain ⟨c,rest⟩ := source_clause_excess b body next req (by rw [item,fresh])
    (by rw [exit.program,exit.deferred]; exact large)
  exact ⟨q,c,req,item,rest⟩

end RustM4.Configured.SourceGraphRoom
