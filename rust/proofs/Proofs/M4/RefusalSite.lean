import Proofs.M4.Bridge
import Proofs.M4.InspectionTable

/-! On a repeated bundle the first child that no longer fits supplies
the location. An absent memo entry is not itself a cycle. The frame
around the bundle supplies the fallback if no child has a fault. -/

namespace RustM4.Structural

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {d : Diagram} {w : preflight.Walk} {p : Part} {path : preflight.Path}
  {n : Nat} {s : Option graph.Site}

variable {anc : List Part}

theorem Memo.closedAt {h} (m : Memo d w anc) (read : Measured w p (some h)) :
    p ∉ anc := by
  intro member
  obtain ⟨i,hit,cost⟩ := read
  rw [m.cell hit member] at cost
  cases cost

theorem misfit (memo : Memo d w anc)
    (part : Charge g w.profile path.nearest p n s) (prior : Usize) :
    ∃ r, preflight.Walk.misfit w g p prior path.nearest = .ok r ∧
      Probe d w.limit (reached w) anc p prior.val s r := by
  have ok := memo.index
  have bounds := memo.ok
  rw [preflight.Walk.misfit,key,bind_ok]
  cases eq : address p with
  | mk a b =>
    by_cases has : ∃ i, At w p i
    · obtain ⟨i,hit⟩ := has
      have call := seen ok hit
      simp only [eq] at call
      have pos := bounds.bounds _ _ _ hit
      have read := List.getElem?_eq_getElem pos
      cases val : w.heights.val[i.val] with
      | none =>
        rw [val] at read
        exact ⟨_,by simp [(measure part).1,call,fetch,read],.cycle ⟨i,hit⟩ (memo.exactAt p none ⟨i,hit,read⟩)⟩
      | some a =>
        rw [val] at read
        have stored : Measured w p (some a) := ⟨i,hit,read⟩
        refine ⟨_,?_,.height ⟨i,hit⟩ (memo.closedAt stored) (memo.exactAt p (some a) stored)⟩
        simp [(measure part).1,call,fetch,read,exceeds]
        split <;> rfl
    have call := absent ok has
    simp only [eq] at call
    exact ⟨none,by simp [(measure part).1,call],.absent has⟩

private theorem skipped {it : Iter graph.Node} {xs : List graph.Node} (tail : Rest it xs)
    (w : preflight.Walk) (g : graph.Graph) (b : Bool) (rows : graph.Rows) (path : preflight.Path)
    (bad : preflight.Rejection) :
    preflight.Walk.refused_loop it w g rows b path (some bad) = .ok (w,path,some bad) := by
  induction xs generalizing it with
  | nil =>
    rw [preflight.Walk.refused_loop,exhausted tail,bind_ok]
    rfl
  | cons n xs ih =>
    obtain ⟨j,get,more⟩ := RustM2.more tail
    rw [preflight.Walk.refused_loop,get,bind_ok]
    simp [core.option.Option.is_none,ih more]

theorem bundle_fault (layout : Layout g w.profile d) (memo : Memo d w anc) {rows : graph.Rows} {b : Bool}
    (here : preflight.Part.Rows rows b ∈ d.nodes) {xs : List graph.Node}
    (edges : ∀ x ∈ xs, rowEdge x ∈ d.edges (.Rows rows b))
    {it : Iter graph.Node} (tail : Rest it xs) (path : preflight.Path) :
    ∃ out, preflight.Walk.refused_loop it w g rows b path none = .ok (w,path,out) ∧
      FirstFault g w.profile d w.limit (reached w) anc (.Rows rows b) path.prior.val path.nearest xs out := by
  induction xs generalizing it with
  | nil =>
    exact ⟨none,by rw [preflight.Walk.refused_loop,exhausted tail,bind_ok];rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨j,get,more⟩ := RustM2.more tail
    have edge := edges _ List.mem_cons_self
    have target := layout.closed _ here _ edge
    change preflight.Part.Expr x ∈ d.nodes at target
    have fee := transition (layout.arcs _ here) (layout.arcs _ target)
    let extra := toll g w.profile (.Rows rows b) (.Expr x) (d.edges (.Expr x))
    have value : extra.val = d.extra (.Rows rows b) (.Expr x) :=
      (toll_value ..).trans (layout.bridges _ here _ edge).symm
    obtain ⟨site,charge⟩ := layout.charges _ target path.nearest
    obtain ⟨bad,check,exact'⟩ := misfit (path := path) memo charge
      (core.num.Usize.saturating_add path.prior extra)
    rw [saturated,value] at exact'
    rw [preflight.Walk.refused_loop,get,bind_ok]
    cases bad with
    | some r =>
      refine ⟨some r,?_,.stop charge exact'⟩
      unfold extra at check
      simp [core.option.Option.is_none,fee,lift,check,skipped more]
    | none =>
      obtain ⟨out,run,first⟩ := ih (fun n mem => edges n (List.mem_cons_of_mem _ mem)) more
      refine ⟨out,?_,.next charge exact' first⟩
      unfold extra at check
      simp [core.option.Option.is_none,fee,lift,check,run]

theorem refusal_total (layout : Layout g w.profile d) (memo : Memo d w anc) (here : p ∈ d.nodes) (path : preflight.Path) :
    ∃ err, preflight.Walk.refused w g p path = .ok err ∧
      Revisit g w.profile d w.limit (reached w) anc p path.prior.val path.nearest err := by
  obtain ⟨site,charge⟩ := layout.charges _ here path.nearest
  obtain ⟨r,test,reason⟩ := misfit (path := path) memo charge path.prior
  cases p with
  | Rows rows b =>
    have ready := layout.arcs _ here
    generalize eq : d.edges (.Rows rows b) = es at ready
    unfold Inspected at ready
    cases ready with
    | @rows _ v _ read =>
      have bundle : graph.Graph.bundle_items g rows = .ok (alloc.vec.Vec.deref v) := by
        simp [graph.Graph.bundle_items,fetch,read]
      have rest : Rest ⟨alloc.vec.Vec.deref v,0⟩ v.val := by simp [Rest]
      obtain ⟨out,run,first⟩ := bundle_fault layout memo here
        (fun x mem => by rw [eq]; exact List.mem_map_of_mem mem) rest path
      refine ⟨out.getD (.Depth w.limit path.nearest),?_,v,out,read,first,rfl⟩
      rw [preflight.Walk.refused]
      simp only [bundle,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
      cases out <;> simp [run]
  | _ =>
    refine ⟨r.getD (.Depth w.limit path.nearest),?_,site,r,charge,reason,rfl⟩
    cases r <;> simp [preflight.Walk.refused,test]

end RustM4.Structural
