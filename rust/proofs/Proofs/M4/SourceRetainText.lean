import Proofs.M4.Iteration

/-! A clause that is selected later is copied from the headers that the parser
and the loader wrote. The passes change the bodies, so this stage saves the
headers first. It starts at the current length of the saved text and follows
the body table to its end. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

namespace SourceRetainText

/-- Each step reads the body at the current length and appends its header.
The loop stops at the first missing body. A text that is already as long as
the table, or longer, comes back unchanged. -/
private theorem saved {g : graph.Graph} {v w : alloc.vec.Vec materialization.Original}
    (call : materialization.Deferred.retain_loop v g = .ok w) :
    w.val = v.val ++ (g.bodies.val.drop v.val.length).map (fun b =>
      ({kind := b.kind, opens := b.opens, output := b.output,
        parameters := b.parameters} : materialization.Original)) := by
  rw [materialization.Deferred.retain_loop] at call
  obtain ⟨o,read,call⟩ := returned call
  have here : g.bodies.val[v.val.length]? = o := by
    rw [fetch,RustM2.deref_val,alloc.vec.Vec.len_val] at read
    exact Result.ok_injective read
  cases o with
  | none =>
    cases Result.ok_injective call
    simp [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp here)]
  | some b =>
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨x,push,rest⟩ := returned call
    have grown := pushed (lt.trans_le g.bodies.property) push
    rw [saved rest,grown,List.drop_eq_getElem_cons lt]
    simp only [List.length_append,List.length_singleton,List.map_cons,
      List.append_assoc,List.singleton_append]
termination_by g.bodies.val.length - v.val.length
decreasing_by rw [grown]; simp; omega

end SourceRetainText

/-- With a nonempty region table the stage keeps the earlier text and appends
the header of every later body, in table order. The earlier text can have any
contents and any length, also past the end of the table. -/
theorem source_retain_text {d u : materialization.Deferred} {g : graph.Graph} {s : scope.Scopes}
    {p : prelude.Prelude}
    (call : materialization.Deferred.retain d g s p = .ok u)
    (used : s.regions.val ≠ []) :
    u.text.val = d.text.val ++
      (g.bodies.val.drop d.text.val.length).map (fun b =>
        ({kind := b.kind, opens := b.opens, output := b.output,
          parameters := b.parameters} : materialization.Original)) := by
  obtain ⟨_,empty,call⟩ := returned call
  cases Result.ok_injective empty
  rw [ite_eq_right (by simpa using used)] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,run,call⟩ := returned call
  cases Result.ok_injective call
  exact SourceRetainText.saved run

end RustM4.Clauses
