import Proofs.M4.SourceVisitBody

/-! A seen occurrence has a physical handle and a retained owner
path. For the selected occurrences the local algorithm check is the
remaining input to entering a frame. Pending bodies use Waiting.step. -/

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


include facts bounds layout start active nodes edges in
theorem visit_location {f : Frame} (seen : Seen g keep (.Expr i) f) :
    f.part ∈ r.nodes ∧ Examined g i r f.part ∧ KeptPath keep f.path := by
  induction seen with
  | root => exact ⟨nodes.symm ▸ start,.inl ⟨active.start,.here⟩,by simp [KeptPath]⟩
  | @under f cs c _ down mem ih =>
    obtain ⟨parent,here,known⟩ := ih
    refine ⟨?_,here.child active facts.parents bounds down mem,known.child down mem⟩
    obtain ⟨_,_,read,e,edge,eq⟩ := here.below facts.parents bounds down mem
    obtain ⟨kids,perm⟩ := edges _ parent
    rw [children_same read kids] at edge
    rw [←eq,nodes]
    exact layout.closed _ (nodes ▸ parent) e (perm.mem_iff.mp edge)

include facts bounds layout start depth active nodes edges scan marks reg

theorem visit_entry {q : Part} {label : Option graph.Member}
    (vis : VisitNames g i r R keep) (checks : AlgorithmChecks g i r s keep R)
    (seen : Seen g keep (.Expr i) ⟨q,path,title⟩) (yes : available g q = true)
    (live : Live g keep R state) (stack : Stack state.todo rest)
    (code : Coded state.chains.slots.val k path)
    (tag : Tagged g label title) (room : rest.length < Usize.max) :
    ∃ z, admission.validation.Validation.enter state g s ⟨q,k,label,0#usize⟩ = .ok z ∧
      Entered g (selected g r) (.Expr i) keep R state ⟨q,path,title⟩ rest z := by
  obtain ⟨_,examined,owners⟩ := visit_location facts bounds layout start active nodes edges seen
  have here := examined.live yes
  have needs := vis.needs q here.2
  by_cases plain : ∀ j, q ≠ .Body j
  · exact visit_part facts bounds layout start depth active nodes edges scan marks reg here
      needs plain live stack owners code tag room
  obtain ⟨j,h⟩ := Classical.not_forall.mp plain
  cases Classical.byContradiction h
  exact visit_body facts bounds layout start depth active nodes edges scan marks reg here
    needs checks seen live stack owners code tag room

end RustM4.SourceAdmission
