import Proofs.M4.ImportCapture

/-! Each successful binding writes a new helper and a new projection.
The declaration is inserted into the importing unit's own scope. -/

namespace RustM4.SourceImage.Imported.Stored

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h : graph.Graph} {i : Nat} {x : graph.Algorithm}
  {owner : graph.Instance} {r : lower.Region} {text : Slice U16}
  {src : graph.Property} {sigId : graph.Patterns}

private theorem projections {it : Cursor raw.Pattern} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (old : Stored i x g) (past : i < owner.val)
    (call : lower.Region.assignment_loop it r owner src text g sigId = .ok h) :
    Stored i x h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact old
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,n⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    obtain ⟨⟨_,_⟩,value,call⟩ := returned call
    obtain ⟨⟨output,_⟩,bundle,call⟩ := returned call
    obtain ⟨⟨binding,_⟩,editHelper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,_⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,singleton,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,insert,call⟩ := returned call
    obtain ⟨added,first⟩ := (old.names n).fresh slot
    have read := (added.expression value).single bundle
    have marked := read.revised editHelper {binding with
      parameters := sigId,output,assignment := some (.Helper sigId it.count)} first
    obtain ⟨placed,second⟩ := marked.fresh projection
    have ready := ((placed.expression callee).expression arg).single args
    have sent := (ready.expression invoke).single singleton
    have set := sent.revised editWrapper {wrapper with
      output := rows,assignment := some (.Projection src.body it.count)} second
    rw [List.length_cons] at bound
    exact ih more (by omega) (set.declared insert past) call

theorem assignment (old : Stored i x g) (past : i < owner.val) {v : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src v text g = .ok h) : Stored i x h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  exact projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) (old.unpack first) past call

end RustM4.SourceImage.Imported.Stored
