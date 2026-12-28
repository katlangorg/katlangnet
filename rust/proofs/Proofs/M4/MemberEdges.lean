import Proofs.M4.ArmEdges

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {id : graph.Instance} {a : graph.Algorithm}
variable {ms : List graph.Member} {edges : List Arc}

theorem member_at (look : List.Forall₂ (memberEdge g) ms edges) {i : Nat} {m}
    (hit : ms[i]? = some m) :
    ∃ arc, edges[i]? = some arc ∧ memberEdge g m arc := by
  induction look generalizing i with
  | nil => simp at hit
  | cons pair _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨_,rfl,pair⟩
    | succ i => exact ih hit

theorem member_edges (get : g.bodies.val[id.val]? = some a)
    (look : List.Forall₂ (memberEdge g) a.properties.val edges) (i : Usize) :
    preflight.edges.members g id i = .ok ((contents a edges)[i.val]?) := by
  rw [preflight.edges.members,(Admit.body_iff _ _ _).mpr get,bind_ok]
  by_cases zero : i = 0#usize
  · simp [contents,zero,preflight.edges.one,bare]
  let j := core.num.Usize.saturating_sub i 1#usize
  have pos : i.val = j.val + 1 := Ownership.step_one zero
  have size := look.length_eq
  rw [ite_eq_right zero,contents,pos,List.getElem?_cons_succ]
  cases hit : a.properties.val[j.val]? with
  | some m =>
    have below : j.val < edges.length := by
      rw [←size]
      exact (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨arc,edge,p,b,member,body,defn⟩ := member_at look hit
    rw [List.getElem?_append_left below,edge,defn]
    have prop := (Admit.property_iff _ _ _).mpr member
    have read := (Admit.body_iff _ _ _).mpr body
    unfold j at hit
    cases tag : b.module <;> simp [lift,fetch,hit,prop,read,core.option.Option.is_some,tag]
  | none =>
    have enough : edges.length ≤ j.val := by rw [←size];exact List.getElem?_eq_none_iff.mp hit
    rw [List.getElem?_append_right enough]
    unfold j at hit
    simp [RustM3.sub_val] at hit
    simp [lift,fetch,List.getElem?_eq_none hit,payload_edges get,RustM3.sub_val,j,size]

end RustM4.Structural
