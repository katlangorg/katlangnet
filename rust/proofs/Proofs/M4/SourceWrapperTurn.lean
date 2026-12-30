import Proofs.M4.SourceRegionMembers

/-! Enter the source wrapper on a returned walk. The catalog starts
empty, so the first expression cannot be a clean memo hit. A failed
allocation would force a stopped final meter. The remaining work is
exactly the More frame for the actual wrapper. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children)

private theorem running {g : graph.Graph} {s : admission.order.Order} {z : Validation}
    {t out} (loop : admission.validation.check_loop g s z = .ok (t,out))
    (ok : t.failure = none) (halt : Halt g s z (fun _ => False)) : False := by
  obtain ⟨_,_,other,_,bad⟩ := halt
  cases Result.ok_injective (loop.symm.trans other)
  obtain ⟨_,_,absurd⟩ := bad ok
  exact absurd

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))

include facts bounds layout start depth active nodes edges

theorem wrapper_catalog {s : admission.order.Order} {keep : graph.Instance → Bool}
    (scan : admission.order.declarations g (.Expr i) = .ok s) (marks : Listing s keep)
    {state : Validation} {t out} (entry : SourceMeter.Entered g s (.Expr i) keep state)
    (loop : admission.validation.check_loop g s state = .ok (t,out)) (ok : t.failure = none)
    (reg : Regions.Storage g (selected g r) (.Expr i) state.regions s.after.val)
    (needs : ∀ a, Regions.Free state.regions (.Expr i) a ↔
      Regions.External g (selected g r) a (.Expr i)) :
    ∃ z, admission.validation.check_loop g s z = .ok (t,out) ∧
      Live g keep state.regions z ∧ Stack z.todo [.More ⟨.Expr i,0#usize,none,0#usize⟩] ∧
      z.chains = state.chains ∧ z.heads = state.heads ∧
      Saved g (selected g r) (.Expr i) (.Expr i) [] z.chains.slots.val z.visited ∧
      (∀ q k, Visited z.visited q k → q = .Expr i) := by
  rcases advance_loop (s := s) (P := fun _ => False) entry.live with halt|⟨clock,bill,live⟩
  · exact False.elim (running loop ok halt)
  obtain ⟨jobs,pop,tail⟩ := Stack.pop entry.stack
  let before := {state with clock, todo := jobs}
  have ready : Live g keep before.regions before := live.todo jobs
  obtain ⟨b,keys,m,first,lookup,_⟩ :=
    source_first facts bounds layout start depth active nodes edges scan marks
      (q := .Expr i) (state := before) (path := []) (n := Usize.max) .here
      (by intro row _; simp) reg ready needs (by simp [KeptPath]) .nil
  let visited := {before with visited := keys,clock := m}
  let frame : HostRules.Point := ⟨.Expr i,0#usize,none,0#usize⟩
  cases b
  · have skip : admission.validation.Validation.enter before g s frame = .ok visited := by
      simp only [admission.validation.Validation.enter,frame,first,bind_ok,uncurry_apply_pair,
        Bool.false_eq_true,ite_false,visited]
    have same := step_enter entry.live.calm bill pop skip
    have failed : m.failure ≠ none := by
      intro clean
      obtain ⟨j,_,record,_⟩ := lookup.answer clean
      exact entry.unseen _ j (record.hit.mp rfl).2
    exact False.elim (running (same.symm.trans loop) ok
      (exhausted_loop (v := visited) (lookup.advances.charge ready.charged) failed))
  obtain ⟨more,push,stack⟩ := Stack.push tail (.More frame : Job)
    (by have := RustM2.room; simp; omega)
  let next := {visited with todo := more}
  have go : admission.validation.Validation.enter before g s frame = .ok next := by
    change walk.Pending.push before.todo (.More frame : Job) = .ok more at push
    unfold frame at push
    simp only [admission.validation.Validation.enter,frame,first,bind_ok,uncurry_apply_pair,
      ite_true,push,next,visited]
  have same := step_enter entry.live.calm bill pop go
  have clear := lookup.more rfl
  refine ⟨next,same.symm.trans loop,(ready.advance lookup.advances clear lookup.visited).todo more,
    stack,rfl,rfl,lookup.saved clear,?_⟩
  obtain ⟨_,_,record,_⟩ := lookup.answer clear
  intro q k hit
  rcases record.noted.back q k hit with old|⟨eq,_⟩
  · exact (entry.unseen q k old).elim
  exact eq

theorem wrapper_turn {s : admission.order.Order} {keep : graph.Instance → Bool}
    (scan : admission.order.declarations g (.Expr i) = .ok s) (marks : Listing s keep)
    {state : Validation} {t out} (entry : SourceMeter.Entered g s (.Expr i) keep state)
    (loop : admission.validation.check_loop g s state = .ok (t,out)) (ok : t.failure = none)
    (reg : Regions.Storage g (selected g r) (.Expr i) state.regions s.after.val)
    (needs : ∀ a, Regions.Free state.regions (.Expr i) a ↔
      Regions.External g (selected g r) a (.Expr i)) :
    ∃ z, admission.validation.check_loop g s z = .ok (t,out) ∧
      Live g keep state.regions z ∧ Stack z.todo [.More ⟨.Expr i,0#usize,none,0#usize⟩] ∧
      z.chains = state.chains ∧ z.heads = state.heads ∧
      Saved g (selected g r) (.Expr i) (.Expr i) [] z.chains.slots.val z.visited := by
  obtain ⟨z,run,live,stack,chains,heads,saved,_⟩ :=
    wrapper_catalog facts bounds layout start depth active nodes edges scan marks entry loop ok reg needs
  exact ⟨z,run,live,stack,chains,heads,saved⟩

end RustM4.SourceAdmission
