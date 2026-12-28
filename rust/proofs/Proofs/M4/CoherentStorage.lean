import Proofs.M4.Descriptions
import Proofs.M4.Provenance
import Proofs.M4.ParentGraph

/-! Registration preserves the original rows and pattern groups. A fresh
view has an empty output and one property handle per declaration. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2 Structural
open katlang_kernel.admission.provenance

namespace Registration

private theorem next {g t a b l ps} (step : Adds g a l ps t b) (empty : Ownerless g)
    (small : Payloads g) (len : Small l.declarations.val) :
    Ownerless t ∧ t.rows = g.rows ∧ Payloads t := by
  obtain ⟨k,i,ids,_,slot,levels,views,range,_⟩ := step.entry
  have rows : t.rows = g.rows := (congrArg graph.Graph.rows step.frame).trans rfl
  have groups : t.patterns = g.patterns := (congrArg graph.Graph.patterns step.frame).trans rfl
  refine ⟨?_,rows,⟨by rw [groups]; exact small.groups,by rw [rows]; exact small.rows,?_⟩⟩
  · intro l' mem
    rw [levels] at mem
    unfold EmptyAt
    rw [views]
    rcases List.mem_append.mp mem with old|here
    · obtain ⟨x,get,rest⟩ := empty _ old
      exact ⟨x,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get],rest⟩
    cases List.mem_singleton.mp here
    exact ⟨view g.next_identity l ps ids,by simp [slot],rfl,rfl⟩
  · intro x mem
    rw [views] at mem
    rcases List.mem_append.mp mem with old|here
    · exact small.members x old
    cases List.mem_singleton.mp here
    have same := congrArg List.length range
    simp only [List.length_map,List.length_range'] at same
    simpa only [Small,view,same] using len

theorem keeps_payloads {g t a b ps} (pack : Packed g a ps t b) (empty : Ownerless g)
    (small : Payloads g) (len : ∀ p ∈ ps, Small p.1.declarations.val) :
    Ownerless t ∧ t.rows = g.rows ∧ Payloads t := by
  induction pack with
  | nil => exact ⟨empty,rfl,small⟩
  | more added _ ih =>
    obtain ⟨valid,eq,sizes⟩ := next added empty small (len _ List.mem_cons_self)
    obtain ⟨owner,rows,out⟩ := ih valid sizes (fun _ h => len _ (List.mem_cons_of_mem _ h))
    exact ⟨owner,rows.trans eq,out⟩

end Registration

theorem reachable_below {d : Diagram} {r : ParentGraph.Network} {root p : Part} {m : Nat}
    (edges : r.children = d.edges) (fits : Below d root m) (hit : ParentGraph.Reached r root p) :
    Below d p m := by
  induction hit with
  | here => exact fits
  | next _ step ih =>
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp step
    rw [edges] at mem
    exact (ih.drop mem).2.raise (Nat.sub_le ..)

theorem order_member {r : ParentGraph.Network} {root : Part} {ps : List graph.Parent}
    (order : ParentGraph.Order r root ps) {q : graph.Parent} (mem : q ∈ ps) :
    ParentGraph.Reached r root (.Level q) := by
  obtain ⟨xs,tour,rfl⟩ := order
  obtain ⟨p,seen,yes⟩ := List.mem_filterMap.mp mem
  cases p <;> simp [ParentGraph.parent] at yes
  subst q
  exact (tour.exact _).mp seen

end RustM4.Host
