import Proofs.M4.SourceRegionMembers
import Proofs.M4.SourceVisitReuse

/-! A selected visit can reuse a key, exhaust the meter, or register
a new visit. The key is computed on the path after any module reset.
Placement and saving concern the original frame. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children Part)

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    {s : admission.order.Order} {keep : graph.Instance → Bool} {R : Regions.Store}
    (scan : admission.order.declarations g (.Expr i) = .ok s) (marks : Listing s keep)
    (reg : Regions.Storage g (selected g r) (.Expr i) R s.after.val)
    {state : Validation} {rest : List Job} {k : Usize} {path : Path} {title : Option graph.Name}

include facts bounds layout start depth active nodes edges scan marks reg

theorem visit_lookup {q : Part} {probe : Path}
    (seen : Reached (selected g r) (.Expr i) q)
    (needs : ∀ a, Regions.Free R q a ↔ Regions.External g (selected g r) a q)
    (live : Live g keep R state) (stack : Stack state.todo rest)
    (owners : KeptPath keep probe) (code : Coded state.chains.slots.val k probe)
    (place : ∀ j, Placed g R state.chains.slots.val q j probe →
      Placed g R state.chains.slots.val q j path)
    (retain : ∀ c, Saved g (selected g r) (.Expr i) q probe state.chains.slots.val c →
      Saved g (selected g r) (.Expr i) q path state.chains.slots.val c) :
    ∃ b c m, admission.validation.Validation.first state s q k =
      .ok (b,{state with visited := c,clock := m}) ∧
      (b = false → Entered g (selected g r) (.Expr i) keep R state ⟨q,path,title⟩ rest
        {state with visited := c,clock := m}) ∧
      (b = true → Live g keep R {state with visited := c,clock := m} ∧
        Saved g (selected g r) (.Expr i) q path state.chains.slots.val c ∧
        ∃ j, Placed g R state.chains.slots.val q j path ∧ Noted state.visited q j true c) := by
  obtain ⟨b,c,m,run,h,_⟩ := source_first facts bounds layout start depth active nodes edges
    scan marks (state := state) (n := Usize.max) seen (by intro row _; simp)
    (by rw [live.regions]; exact reg) (by rw [live.regions]; exact live)
    (by rw [live.regions]; exact needs) owners code
  have info (ok : m.failure = none) :
      ∃ j, Placed g R state.chains.slots.val q j path ∧ Noted state.visited q j b c := by
    obtain ⟨j,placed,record,_⟩ := h.answer ok
    rw [live.regions] at placed
    exact ⟨j,place j placed,record.noted⟩
  refine ⟨b,c,m,run,?_,?_⟩
  · intro no
    by_cases ok : m.failure = none
    · obtain ⟨j,placed,noted⟩ := info ok
      refine .again (noted.old no) placed noted.kept ?_ (live.advance h.advances ok h.visited)
        stack rfl (retain _ (h.saved ok))
      intro q' j' hit
      rcases noted.back _ _ hit with prior|⟨rfl,rfl⟩
      · exact prior
      · exact noted.old no
    exact .limit (h.advances.charge live.charged) ok
  · intro yes
    have ok := h.more yes
    exact ⟨live.advance h.advances ok h.visited,retain _ (h.saved ok),yes ▸ info ok⟩

end RustM4.SourceAdmission
