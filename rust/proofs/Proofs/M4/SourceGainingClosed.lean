import Proofs.M4.SourceGainingMarker
import Proofs.M4.SourceScheduledReportsClosed

/-! The reports about the names that nothing declares. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports
open scoped SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {z : budget.Meter}
  {u : overlay.Map} {i : graph.Instance} {n : graph.Node}
  {Fit : katlang_kernel.«structure».gain.Gains → Prop} {x : katlang_kernel.«structure».gain.Gains}

private theorem stored (b : Board g p s f u) (low : n.val < g.nodes.val.length) :
    graph.Graph.expr p n ⦃ e => e ∈ g.nodes.val ⦄ :=
  returns ((Admit.expr_iff ..).mpr (ahead b.nodes (List.getElem?_eq_getElem low)))
    (List.getElem_mem low)

private theorem closed_loop (b : Board g p s f u) (e : Settling g p s f z Fit)
    (one : i.val < g.bodies.val.length) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (o : reports.Reports)
      (x : katlang_kernel.«structure».gain.Gains) (t : scope.Index Unit), Rest it xs →
      (∀ n ∈ xs, n.val < g.nodes.val.length) → Fit x → Aligned t →
      t.entries.val.length + xs.length ≤ Usize.max →
      katlang_kernel.reports.detection.closed_loop it p s f u i o x t ⦃ z => z.1.imports = o.imports ∧ Fit z.2 ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it o x t rest _ fit _ _
    rw [katlang_kernel.reports.detection.closed_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨rfl,fit⟩
  | cons n xs ih =>
    intro it o x t rest low fit good room
    obtain ⟨next,get,later⟩ := RustM2.more rest
    have here := low n List.mem_cons_self
    simp only [List.length_cons] at room
    have on := fun o x t fit good room =>
      ih next o x t later (fun x hit => low x (List.mem_cons_of_mem _ hit)) fit good room
    have stay := on o x t fit good (by omega)
    rw [katlang_kernel.reports.detection.closed_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (stored b here) (fun e1 mem => ?_)
    cases eq : e1.term
    case Read word =>
      have spelled := b.named e1 mem word eq
      dsimp only
      refine via _ (site_runs s n) (fun o1 _ => ?_)
      cases o1 with
      | none => exact stay
      | some r =>
        dsimp only
        split
        · exact stay
        refine via _ (referred b.held here) (fun y ok => ?_)
        refine via (fun _ : Bool => True) (by choices) (fun d _ => ?_)
        split
        case isFalse => exact stay
        refine via _ (b.guard n) (fun o1 whole => ?_)
        refine via _ (truly (index_runs good word 0#usize)) (fun old _ => ?_)
        split
        case isFalse => exact stay
        refine via _ (b.participates o1 whole) (fun d _ => ?_)
        split
        case isFalse => exact stay
        refine via _ (e.certain b.toDetector fit one o1 (fun n hit => (whole n hit).written)) ?_
        rintro ⟨d,x1⟩ fit1
        simp only [uncurry_apply_pair]
        split
        case isFalse => exact on o x1 t fit1 good (by omega)
        refine via _ (e.settled b.toDetector fit1 one word spelled none (by simp)) ?_
        rintro ⟨d,x2⟩ fit2
        simp only [uncurry_apply_pair]
        split
        case isFalse => exact on o x2 t fit2 good (by omega)
        obtain ⟨fresh,v,put,good1,_,size⟩ := Ownership.insert good word 0#usize () (by omega)
        rw [put,bind_ok]
        simp only [uncurry_apply_pair]
        have few : v.entries.val.length ≤ t.entries.val.length + 1 := by
          split at size
          · rw [size.1,List.length_append,List.length_singleton]
          · rw [size]
            exact Nat.le_succ _
        refine via _ (b.tells (here.trans_le b.nodes.length_le) o _) (fun o2 same => ?_)
        obtain ⟨z,run,eq,fit3⟩ := finishes (on o2 x2 v fit2 good1 (by omega))
        exact returns run ⟨eq.trans same,fit3⟩
    all_goals exact stay

/-- The reports about the names that nothing declares. -/
theorem Settling.closes (e : Settling g p s f z Fit) (b : Board g p s f u) (fit : Fit x)
    (one : i.val < g.bodies.val.length) (o : reports.Reports) :
    katlang_kernel.reports.detection.closed p s f u i o x ⦃ z => z.1.imports = o.imports ∧ Fit z.2 ⦄ := by
  unfold katlang_kernel.reports.detection.closed
  obtain ⟨t,new,good,nil,_⟩ := Ownership.empty Unit
  rw [new,bind_ok]
  refine via _ (summary_runs b.held one) (fun y ok => ?_)
  refine via _ (iter_runs y.detected) (fun it rest => ?_)
  refine closed_loop b e one _ it o x t rest
    (b.recorded.detected y (List.mem_of_getElem? ok.1)) fit good ?_
  have := y.detected.property
  simp only [nil,List.length_nil,Nat.zero_add]
  exact this

end RustM4.Configured.SourceGaining
