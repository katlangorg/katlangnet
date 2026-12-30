import Proofs.M4.IdleSummary

/-! No scheduled root. Populate the summary and reference arrays
at their actual graph lengths, including unreachable storage. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes}

def Blank (xs : Vec «structure».Summary) : Prop :=
  ∀ x ∈ xs.val, x.row = none ∧ x.providers.val = []

theorem summaries (quiet : Quiet g s) (v : Vec «structure».Summary)
    (low : v.val.length ≤ g.bodies.val.length) (clear : Blank v) :
    ∃ ys : Vec «structure».Summary, «structure».Facts.extend_loop0 v g s =
        .ok (ys,g.levels,g.next_identity,g.names,g.nodes,g.rows,g.links,g.patterns,g.bodies,g.members) ∧
      ys.val.length = g.bodies.val.length ∧ Blank ys := by
  rw [«structure».Facts.extend_loop0]
  by_cases lt : v.val.length < g.bodies.val.length
  · have less : alloc.vec.Vec.len v < alloc.vec.Vec.len g.bodies := by simpa using lt
    have access : (alloc.vec.Vec.len v).val < g.bodies.val.length := by simpa using lt
    obtain ⟨x,make,empty⟩ :=
      quiet.summary (i := alloc.vec.Vec.len v) (List.getElem?_eq_getElem access)
    obtain ⟨w,push,add⟩ := RustM2.push v x (lt.trans_le g.bodies.property)
    have size : w.val.length = v.val.length + 1 := by simp [add]
    have ok : Blank w := by
      intro y mem
      rw [add,List.mem_append,List.mem_singleton] at mem
      rcases mem with old|rfl
      · exact clear _ old
      exact empty
    simp only [ite_eq_left less,make,bind_ok,push]
    exact summaries quiet w (by omega) ok
  have no : ¬alloc.vec.Vec.len v < alloc.vec.Vec.len g.bodies := by simpa using lt
  exact ⟨v,by rw [ite_eq_right no],by omega,clear⟩
termination_by g.bodies.val.length - v.val.length
decreasing_by omega

def unseen : «structure».Reference :=
  {resolution := .Unused, route := .Pending, receiver := .Pending, written := none,
   «open» := .Pending, lowered := none, participates := false, non_runtime := false}

theorem references (nodes : Vec graph.Expression) (v : Vec «structure».Reference)
    (low : v.val.length ≤ nodes.val.length) :
    ∃ ys, «structure».Facts.extend_loop1 v nodes = .ok ys ∧
      ys.val = v.val ++ List.replicate (nodes.val.length - v.val.length) unseen := by
  rw [«structure».Facts.extend_loop1]
  by_cases lt : v.val.length < nodes.val.length
  · have less : alloc.vec.Vec.len v < alloc.vec.Vec.len nodes := by simpa using lt
    obtain ⟨w,push,add⟩ := RustM2.push v unseen (lt.trans_le nodes.property)
    have size : w.val.length = v.val.length + 1 := by simp [add]
    obtain ⟨ys,run,ok⟩ := references nodes w (by omega)
    rw [ite_eq_left less,show «structure».Reference.initial = .ok unseen from rfl,bind_ok,push,bind_ok]
    refine ⟨ys,run,?_⟩
    rw [show nodes.val.length - v.val.length = nodes.val.length - w.val.length + 1 by omega,
      List.replicate_succ,ok,add,List.append_assoc,List.singleton_append]
  have no : ¬alloc.vec.Vec.len v < alloc.vec.Vec.len nodes := by simpa using lt
  exact ⟨v,by rw [ite_eq_right no],by simp [show nodes.val.length = v.val.length by omega]⟩
termination_by nodes.val.length - v.val.length
decreasing_by omega

end RustM4.Configured.Idle
