import Proofs.M4.AbsentUnpack

/-! Every assignment target creates a helper, then a projection.
The generated call sees exactly one argument and the callee added
before it. Neither assignment name count nor success is assumed. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

variable {h : graph.Graph} {r : lower.Region} {text : Slice U16}
  {owner : graph.Instance} {src : graph.Property} {sigId : graph.Patterns}

set_option maxHeartbeats 680000 in
private theorem projections {it : Cursor raw.Pattern} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src text g sigId = .ok h) :
    Frame g h (10 * xs.length) := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .same rfl rfl rfl rfl
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨word,names⟩,_,call⟩ := returned call
    obtain ⟨⟨helper,_⟩,slot,call⟩ := returned call
    obtain ⟨⟨_,_⟩,value,call⟩ := returned call
    obtain ⟨⟨output,_⟩,bundle,call⟩ := returned call
    obtain ⟨⟨binding,_⟩,editHelper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨f,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,v⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,singleton,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    have start := (Frame.names g names).trans (fresh slot)
    have read := (inserted value (leaf _ word)).1
    obtain ⟨put,valid,_⟩ := single bundle
    have updated := revise editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)} (fun _ old => ⟨old.1,valid⟩)
    have base := (((start.trans read).trans put).trans updated).trans (fresh projection)
    obtain ⟨node,active,_⟩ := inserted callee (block _ helper)
    obtain ⟨nameRead,_,keep⟩ := inserted arg (leaf _ src.name)
    obtain ⟨add,_,supplied,same⟩ := single args
    have live : f.val < v.nodes.val.length := by rw [same];exact active.trans_le keep
    have step := (inserted invoke (invocation live supplied)).1
    have middle := (((base.trans node).trans nameRead).trans add).trans step
    obtain ⟨one,good,_⟩ := single singleton
    have set := revise editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)} (fun _ old => ⟨old.1,good⟩)
    have done : Frame g _ 10 := ((middle.trans one).trans set).trans (declared stored)
    rw [List.length_cons] at bound
    exact (done.trans (ih more (by omega) call)).raise (by simp;omega)

theorem assignment {v : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src v text g = .ok h) :
    Frame g h (10 * v.val.length) := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  have rest := projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) call
  exact ((unpack first).trans rest).raise (by omega)

end RustM4.Configured.Absent
