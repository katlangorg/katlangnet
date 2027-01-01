import Proofs.M4.Reverse
import Proofs.M4.SourceScheduledReadingsLimitRewriting
import Proofs.M4.SourceRewriteCharge

/-! Space for a sequence of visits, including the final visit when
a storage request fails. An occurrence can make earlier charges of
its own. Only the final charge must cover the growth of the graph. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel SourceScheduledReadings
open RustM4.Applied (State Prefix Visits)

variable {env : scope.Scopes} {sel : signature.Selection} {id : graph.Instance}
  {a b z : State} {n : graph.Node} {ns : List graph.Node} {nodes rows : Nat}

/-- All storage still available to the meter would fit as graph entries. -/
def Reserve (a : State) : Prop :=
  a.meter.storage.val ≤ a.meter.max_storage.val ∧
  extent a.program + (a.meter.max_storage.val - a.meter.storage.val) ≤ 692060160

theorem Reserve.start (ok : Reserve a) : extent a.program ≤ 692060160 := by
  have := ok.2
  omega

/-- This premise concerns only calls reached after a clean prefix.
For each one, the caller gets the starting bound as a hypothesis. -/
def OnPath (env : scope.Scopes) (sel : signature.Selection) (id : graph.Instance)
    (a : State) (ns : List graph.Node) : Prop :=
  ∀ prior n rest, ns = prior ++ n :: rest → ∀ u v : State,
    Visits env sel id a prior u → u.meter.failure = none → extent u.program ≤ 692060160 →
    rewrite.Rewrites.occurrence u.log u.program u.map env sel (id,n) u.meter =
      .ok (v.log,v.program,v.map,v.meter) →
    ∃ nodes rows, Built u.program v.program nodes rows

private theorem on_tail (call : rewrite.Rewrites.occurrence a.log a.program a.map env sel (id,n) a.meter =
    .ok (b.log,b.program,b.map,b.meter)) (path : OnPath env sel id a (n :: ns)) :
    OnPath env sel id b ns := by
  intro prior j rest eq u v visits
  exact path (n :: prior) j rest (by rw [eq]; rfl) u v (.next call visits)

/-- The transfer uses the actual clock of the demand and the final
storage allocation. All earlier charges can only increase the debit. -/
theorem source_paid_step (old : Reserve a)
    (call : rewrite.Rewrites.occurrence a.log a.program a.map env sel (id,n) a.meter =
      .ok (b.log,b.program,b.map,b.meter))
    (made : Built a.program b.program nodes rows) (clean : b.meter.failure = none) :
    Reserve b ∧ extent b.program + a.meter.storage.val ≤ extent a.program + b.meter.storage.val := by
  obtain ⟨before,_,_,steps,_,_,_,paid,_,_⟩ := source_built_charge call made
  obtain ⟨_,_,_,_,_,mid,_,_,_,_,_,_,forward,demand⟩ := steps
  have one : Aged a.meter mid := (Limit.rewrite_forward_Rewrites_forward ..).run _ forward
  have two : Aged mid before := (Limit.rewrite_Rewrites_demanded ..).run _ demand
  have full : Aged a.meter b.meter := (Limit.rewrite_Rewrites_occurrence ..).run _ call
  have used := (one.trans two).spent
  have bounded := full.within old.1
  have same := full.storage
  have growth := (source_built_space made).1
  have cost := paid clean
  have start := old.2
  refine ⟨⟨bounded,?_⟩,by omega⟩
  rw [same] at bounded ⊢
  omega

/-- A paid prefix consumes at least its increase in records. A final
failed step is included in the larger bound, with no second step
after failure. An incoming failure does no work at all. -/
theorem source_prefix_space (walk : Prefix env sel id a ns z) (start : Reserve a)
    (path : OnPath env sel id a ns) :
    extent z.program ≤ 3107979280 ∧
    (z.meter.failure = none → Reserve z ∧
      extent z.program + a.meter.storage.val ≤ extent a.program + z.meter.storage.val) := by
  induction walk with
  | empty | stopped =>
    have := start.start
    exact ⟨by omega,fun _ => ⟨start,le_rfl⟩⟩
  | @paid a n ns b z clear call clean _ ih =>
    obtain ⟨_,_,made⟩ := path [] n ns rfl a b .empty clear start.start call
    obtain ⟨valid,cost⟩ := source_paid_step start call made clean
    obtain ⟨bound,done⟩ := ih valid (on_tail call path)
    refine ⟨bound,fun ok => ?_⟩
    obtain ⟨final,used⟩ := done ok
    exact ⟨final,by omega⟩
  | @last a n ns b j clear call off _ =>
    obtain ⟨_,_,made⟩ := path [] n ns rfl a b .empty clear start.start call
    exact ⟨(source_built_space made).2.1,fun ok => (off ok).elim⟩

end RustM4.Configured.SourceGraphRoom
