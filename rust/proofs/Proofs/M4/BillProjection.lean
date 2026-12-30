import Proofs.M4.BillWrite
import Proofs.M4.BillFresh
import Proofs.M4.AbsentProjection

/-! A deconstruction creates a helper and a wrapper per target.
Only the wrapper is declared. Its fresh address pays for that
declaration. The two outputs use independent freshly appended rows. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h : graph.Graph} {r : lower.Region}

variable {text : Slice U16} {owner : graph.Instance} {src : graph.Property}
  {sigId : graph.Patterns}

private theorem capture {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out)) : Moves g h := by
  induction xs generalizing it ps g with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl _
  | cons p tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact (Step.names _ names).before (ih more call)

theorem Step.unpack {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    Moves g h := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨id,_⟩,first,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (capture (rest_start _) read).before
    ((Step.signature first).before (Step.signature call))

set_option maxHeartbeats 680000 in
private theorem projections {it : Cursor raw.Pattern} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src text g sigId = .ok h) : Moves g h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨word,names⟩,_,call⟩ := returned call
    obtain ⟨⟨helper,withHelper⟩,fresh,call⟩ := returned call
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
    have read := (Step.names g names).before (Step.slot fresh).dropSlot
    have helperChange := Step.output editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)} rfl rfl
    have helperRows := (Step.single bundle).filled helperChange
    have start := (read.before (Step.expression value)).before helperRows
    have operands := ((Step.expression callee).before (Step.expression arg)).before
      (Step.single args).dropRows
    have change := Step.output editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)} rfl rfl
    have result := (Step.single singleton).filled change
    have after := (operands.before (Step.expression invoke)).before result
    have item := ((Step.slot projection).after after).named (Step.declared stored)
    rw [List.length_cons] at bound
    exact (start.before item).before (ih more (by omega) call)

theorem Step.assignment {v : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src v text g = .ok h) :
    Moves g h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  exact (Step.unpack first).before (projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) call)

end RustM4.Configured.Absent.Bill
