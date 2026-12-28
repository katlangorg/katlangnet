import Proofs.M4.AppendStamp

/-! An alias adds its lexical head before
visiting the level's ordinary property names. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {xs : List Part} {s : Order} {p : Part}
    {i : graph.Instance} {a : graph.Algorithm} {ms : List Arc}

theorem Stamped.finish (h : Stamped g d xs p s) (table : Table g d)
    (one : (xs ++ [p]).Nodup) (inside : xs ++ [p] ⊆ d.nodes)
    (id : stored g p = some i) (body : g.bodies.val[i.val]? = some a)
    (props : List.Forall₂ (memberEdge g) a.properties.val ms)
    (edges : a.kind = .Written ∨ d.children p = bodyEdges a ms true)
    (room : xs.length+s.after.val.length < Usize.max) :
    ∃ r, suffix s g a i = .ok r ∧ Tally g d (xs ++ [p]) r ∧ r.after = s.after ∧ r.shared = s.shared := by
  obtain ⟨keys,get,names,decl,same⟩ := h.members.append table one inside id body props
  have ordinary (no : HostRules.target g i = none) :
      Tally g d (xs ++ [p]) (Duplicate.record s keys (sameLevel g p)) := by
    have adds : Adds g i s (Duplicate.record s keys (sameLevel g p)) :=
      ⟨fun n => by rw [no]; simp [Duplicate.record],decl,same,rfl⟩
    exact ⟨h.ids,names,h.heads.weaken (by simp),h.shared,
      h.holds.add id adds⟩
  cases shape : a.kind with
  | Alias target ref flag =>
    have tar : HostRules.target g i = some target := by
      simp [HostRules.target,HostRules.body,body,shape]
    have link : preflight.Part.Expr target ∈ d.nodes := by
      have links := edges.resolve_left (by simp [shape])
      have edge : rowEdge target ∈ d.children p := by simp [links,bodyEdges,contents,payload,shape]
      exact table.closed _ (inside (by simp)) _ edge
    obtain ⟨u,put,heads,lead⟩ := head_insertion body shape table link h.heads (by omega)
    let o : Order := {s with heads := u}
    have start : Names g xs o := ⟨h.members.valid,h.members.size,h.members.first,h.members.known⟩
    obtain ⟨t,run,ok,decl',same'⟩ := start.append table one inside id body props
    have adds : Adds g i s (Duplicate.record o t (sameLevel g p)) := by
      refine ⟨fun n => (lead n).trans (or_congr Iff.rfl ⟨fun l => ⟨target,tar,l⟩,?_⟩),decl',same',rfl⟩
      rintro ⟨t',eq,l⟩
      rw [tar] at eq
      cases eq
      exact l
    refine ⟨Duplicate.record o t (sameLevel g p),?_,⟨h.ids,ok,heads.weaken (by simp),
      h.shared,h.holds.add id adds⟩,rfl,rfl⟩
    simpa [suffix,put,o] using run
  | _ =>
    exact ⟨_,by simpa [suffix,includeHead,admission.order.alias_head,(body_iff ..).mpr body,shape] using get,
      ordinary (by simp [HostRules.target,HostRules.body,body,shape]),rfl,rfl⟩

end RustM4.Admit.Walk
