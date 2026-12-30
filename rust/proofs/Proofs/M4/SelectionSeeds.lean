import Proofs.M4.Iteration

/-! Initial work arrays for selection. The generated system retains
its prefix. It extends each body with simultaneous signature and
row slots, and each expression with a new use. -/

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel RustM2

def unusedOccurrence : signature.Use :=
  {role := .Callable, miss_guard := none, decisive := false, callee := none,
   marker := none, blocked := false, spread_requires_call := false, demand := none}

def initialSignature (a : graph.Algorithm) : signature.Signature :=
  match a.kind with
  | .Native _ => .Known (.External a.parameters)
  | _ => .Absent

theorem reopen_uses (g : graph.Graph) (v : Vec signature.Use)
    (low : v.val.length ≤ g.nodes.val.length) :
    ∃ w, signature.System.reopen_loop0 v g = .ok (w,g.bodies) ∧
      w.val = v.val ++ List.replicate (g.nodes.val.length - v.val.length) unusedOccurrence := by
  rw [signature.System.reopen_loop0]
  by_cases lt : v.val.length < g.nodes.val.length
  · have less : alloc.vec.Vec.len v < alloc.vec.Vec.len g.nodes := by simpa using lt
    obtain ⟨u,add,more⟩ := RustM2.push v unusedOccurrence (lt.trans_le g.nodes.property)
    have size : u.val.length = v.val.length + 1 := by simp [more]
    obtain ⟨w,run,values⟩ := reopen_uses g u (by omega)
    rw [ite_eq_left less,show signature.Use.new = .ok unusedOccurrence from rfl,bind_ok,add,bind_ok]
    refine ⟨w,run,?_⟩
    rw [show g.nodes.val.length - v.val.length = g.nodes.val.length - u.val.length + 1 by omega,
      List.replicate_succ,values,more,List.append_assoc,List.singleton_append]
  have no : ¬alloc.vec.Vec.len v < alloc.vec.Vec.len g.nodes := by simpa using lt
  exact ⟨v,by rw [ite_eq_right no],by simp [show g.nodes.val.length = v.val.length by omega]⟩
termination_by g.nodes.val.length - v.val.length
decreasing_by omega

theorem reopen_heads (bodies : Vec graph.Algorithm) (todo : List graph.Algorithm)
    (old : List graph.Algorithm) (v : Vec signature.Signature) (rows : Vec (Vec graph.Node))
    (parts : bodies.val = old ++ todo) (start : v.val.length = old.length)
    (aligned : rows.val.length = old.length) :
    ∃ w ys, signature.System.reopen_loop1 v rows bodies = .ok (w,ys) ∧
      w.val = v.val ++ todo.map initialSignature ∧
      ys.val = rows.val ++ List.replicate todo.length (alloc.vec.Vec.new graph.Node) := by
  induction todo generalizing old v rows with
  | nil =>
    rw [signature.System.reopen_loop1]
    exact ⟨v,rows,by simp [fetch,parts,start],by simp,by simp⟩
  | cons a rest ih =>
    have fits := bodies.property
    rw [parts,List.length_append,List.length_cons] at fits
    obtain ⟨u,pushHead,heads⟩ := RustM2.push v (initialSignature a) (by omega)
    obtain ⟨rs,pushRows,more⟩ := RustM2.push rows (alloc.vec.Vec.new graph.Node) (by omega)
    obtain ⟨w,ys,run,values,lists⟩ := ih (old ++ [a]) u rs
      (by simp [parts]) (by simp [heads,start]) (by simp [more,aligned])
    refine ⟨w,ys,?_,by simp [values,heads],by simp [lists,more,List.replicate_succ]⟩
    rw [signature.System.reopen_loop1]
    have atHead : bodies.val[(alloc.vec.Vec.len v).val]? = some a := by
      simp [start,parts]
    simp only [fetch,deref_val,atHead,bind_ok]
    cases code : a.kind <;>
      simp only [initialSignature,code] at pushHead <;>
      simp only [pushHead,pushRows,bind_ok,run]

end RustM4.Lifting
