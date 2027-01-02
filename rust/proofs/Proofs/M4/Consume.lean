import Proofs.M4.Insert
import Proofs.M4.Wrap
import Proofs.M4.DemandWork
import Proofs.M4.DemandView

/-! The selected demand admits a stage at the final meter. The actual
preparation and charge, including a possible first storage failure after
insertion, are recorded separately by `Spread.occurrence_steps`. A stage
at the final meter is an existential, not an execution history. -/

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel

def Stage (env : scope.Scopes) (s : signature.Selection) (i : graph.Instance)
    (n : graph.Node) (d : Option Demand) (r : rewrite.Rewrites) (meter : budget.Meter) :
    Prop :=
  ∃ (a b c : Site) (useAt : signature.Use) (choice : Option (Demand × graph.Rows)),
    s.system.uses.val[n.val]? = some useAt ∧ useAt.demand = d ∧
    PreparedRows env s i a useAt.blocked d choice b ∧ Inserted i b choice c ∧
    c.log = r ∧ c.meter = meter ∧
    ∃ out g m, rewrite.Rewrites.lifted_receiver c.program c.overlay s n c.node = .ok (out,g,m)

section

variable {env : scope.Scopes} {s : signature.Selection} {i : graph.Instance}
    {a b c : Site} {block : Bool} {d : Option Demand} {items : Option (Demand × graph.Rows)}

private def priced (a : Site) (x : Usize) : Site :=
  {a with meter := {a.meter with storage := x}}

private theorem Checked.priced {d k yes t} (check : Checked s i a d k yes t) (x : Usize) :
    Checked s i (Lifting.priced a x) d k yes {t with storage := x} :=
  ⟨check.key,DemandWork.reprice check.paid x⟩

private theorem reprice (prep : PreparedRows env s i a block d items b) (x : Usize) :
    PreparedRows env s i (priced a x) block d items (priced b x) := by
  cases prep with
  | none => exact .none
  | blocked => exact .blocked
  | stopped check => exact .stopped (check.priced x)
  | reused check hit => exact .reused (check.priced x) hit
  | missing check miss walk =>
    exact .missing (check.priced x) miss ((DemandWork.sources walk).2 x)
  | built check miss walk make save =>
    exact .built (check.priced x) miss ((DemandWork.sources walk).2 x) make save

private theorem reinsert (step : Inserted i b items c) (x : Usize) :
    Inserted i (priced b x) items (priced c x) := by
  cases step with
  | none => exact .none
  | call built => exact .call built

private def Views (a b : Site) : Prop :=
  ∀ n k t, overlay.Map.view_key a.overlay a.program n k = .ok t →
    overlay.Map.view_key b.overlay b.program n k = .ok t

private theorem prepared_views (prep : PreparedRows env s i a block d items b) : Views a b := by
  intro n k t seen
  cases prep with
  | built _ _ _ make _ => exact DemandView.share_key make seen
  | _ => exact seen

private theorem inserted_views (step : Inserted i b items c) : Views b c := by
  intro n k t seen
  cases step with
  | none => exact seen
  | call built => exact DemandView.insert_key built seen

/-- Only the checked cost is needed. A clean walk can only increase
the available work count and keeps it within the original cap. -/
private theorem checked_cost {d}
    (prep : PreparedRows env s i a false (some d) items b) (ok : b.meter.failure = none) :
    ∃ k t, Checked s i a d k true t ∧ DemandWork.Fits (alloc.vec.Vec.len k.symbols) b.meter := by
  cases prep with
  | stopped check => exact (DemandWork.not_clean check.paid ok).elim
  | reused check _ => exact ⟨_,_,check,DemandWork.fits check.paid⟩
  | missing check _ walk | built check _ walk _ _ =>
    exact ⟨_,_,check,(DemandWork.sources walk).1 ok _ (DemandWork.fits check.paid)⟩

private theorem Checked.transport {d k yes t prior final}
    (check : Checked s i a d k yes t) (keep : Views a c)
    (pay : budget.Meter.spend prior (alloc.vec.Vec.len k.symbols) = .ok (false,final)) :
    Checked s i {c with meter := prior} d k false final := by
  obtain ⟨base,uniform,pair,fixed,view⟩ := check.key
  refine ⟨⟨base,uniform,pair,fixed,?_⟩,pay⟩
  by_cases same : uniform = true
  · rw [ite_eq_left same] at view ⊢
    exact view
  rw [ite_eq_right same] at view ⊢
  exact keep _ _ _ view

/-- In the fresh failure case, use the actual key and the actual
receiver input. The stopped spend witnesses the existential only. -/
private theorem refused {final : budget.Meter}
    (prep : PreparedRows env s i a block d items b) (step : Inserted i b items c)
    (clean : c.meter.failure = none)
    (stopped : final = {c.meter with failure := some (.Storage c.meter.max_storage)}) :
    ∃ x, PreparedRows env s i x block d none {c with meter := final} := by
  cases d with
  | none => exact ⟨_,.none⟩
  | some d =>
    cases block
    case true => exact ⟨_,.blocked⟩
    have same : c.meter = b.meter := by cases step <;> rfl
    rw [same] at clean
    obtain ⟨k,t,check,room⟩ := checked_cost prep clean
    have work : DemandWork.Fits (alloc.vec.Vec.len k.symbols) final := by
      rw [stopped,same]
      exact room
    obtain ⟨prior,pay⟩ := DemandWork.preimage work (by simp [stopped])
    have keep : Views a c := fun _ _ _ view =>
      inserted_views step _ _ _ (prepared_views prep _ _ _ view)
    exact ⟨{c with meter := prior},.stopped (check.transport keep pay)⟩

private theorem stage_after {amount flag final}
    (prep : PreparedRows env s i a block d items b) (step : Inserted i b items c)
    (debit : budget.Meter.allocate c.meter amount = .ok (flag,final)) :
    ∃ x y choice, PreparedRows env s i x block d choice y ∧
      Inserted i y choice {c with meter := final} := by
  rcases DemandWork.allocation debit with same | ⟨clean,stopped⟩
  · rw [same]
    exact ⟨_,_,_,reprice prep final.storage,reinsert step final.storage⟩
  obtain ⟨x,rows⟩ := refused prep step clean stopped
  exact ⟨x,_,none,rows,.none⟩

end

theorem consume {r g m env owner budget r' h u final} {s : signature.Selection} {n : graph.Node}
    {useAt : signature.Use} (read : s.system.uses.val[n.val]? = some useAt)
    (call : rewrite.Rewrites.occurrence r g m env s (owner,n) budget = .ok (r',h,u,final)) :
    Stage env s owner n useAt.demand r' final := by
  obtain ⟨usage,_,_,c,_,out,graph,map,_,_,_,_,_,_,first,_,_,prep,step,log,_,receiver,
    _,_,_,_,_,debit⟩ := Spread.occurrence_steps call
  have actualUse := Result.ok_injective (first.symm.trans (Spread.usage read))
  subst usage
  obtain ⟨x,y,choice,rows,added⟩ := stage_after prep step debit
  exact ⟨x,y,{c with meter := final},useAt,choice,read,rfl,rows,added,log,rfl,
    out,graph,map,receiver⟩

theorem selected_use {r g m env s t owner budget r' h u final original} {n : graph.Node}
    (sealed : Sealed s t original)
    {useAt : signature.Use} (read : s.system.uses.val[n.val]? = some useAt)
    (call : rewrite.Rewrites.occurrence r g m env t (owner,n) budget = .ok (r',h,u,final)) :
    Stage env t owner n (requested s original n) r' final :=
  consume (trace sealed read) call

end RustM4.Lifting
