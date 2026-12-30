import Proofs.M4.ForestSigns
import Proofs.M4.AbsentProjection

/-! The two lists of a deconstruction are registered before the
helpers use the second slot. Every wrapper refers to its own
fresh projection, including the last target. -/

namespace RustM4.Configured.Absent.Forest

open Aeneas.Std katlang_kernel RustM2 Lowering
open Wiring (Vector)
open Ownership.HeadLists (children)

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

variable {text : Slice U16} {owner : graph.Instance} {src : graph.Property}
  {sigId : graph.Patterns}

private theorem capture {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out))
    (flat : Vector 0 ps) : Step g h ∧ Vector 0 out := by
  induction xs generalizing it ps g with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨.refl _,flat⟩
  | cons p tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨step,ok⟩ := ih more call (flat.add push trivial)
    exact ⟨(Step.names _ names).trans step,ok⟩

theorem Step.unpack {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    Safe g → Step g h ∧ Clear h sigId.val := by
  intro safe
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨id,_⟩,first,call⟩ := returned call
  obtain ⟨items,push,call⟩ := returned call
  obtain ⟨start,flat⟩ := capture (rest_start _) read (.empty _)
  have single : children items.val = [id.val] := by
    rw [Host.pushedAny push]
    rfl
  obtain ⟨both,clear⟩ := Step.pair first flat single call (start.keeps safe)
  exact ⟨start.trans both,clear⟩

set_option maxHeartbeats 680000 in
private theorem projections {it : Cursor raw.Pattern} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src text g sigId = .ok h)
    (safe : Safe g) (valid : Clear g sigId.val) : Step g h := by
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
    have put := Step.slot fresh
    have read := ((Step.names g names).trans put).trans (Step.expression value)
    have early := read.trans (Step.single bundle)
    have helperChange := Step.revise editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)}
        fun ok => ⟨early.carry safe valid,ok.arms⟩
    have second := Step.slot projection
    have start := (early.trans helperChange).trans second
    have operands := ((Step.expression callee).trans (Step.expression arg)).trans (Step.single args)
    have written := (operands.trans (Step.expression invoke)).trans (Step.single singleton)
    have change := Step.revise editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)} fun ok =>
        ⟨ok.head,ok.arms⟩
    have after := written.trans change
    have done := (start.trans after).trans (Step.declared stored)
    rw [List.length_cons] at bound
    exact done.trans (ih more (by omega) call (done.keeps safe) (done.carry safe valid))

theorem Step.assignment {v : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src v text g = .ok h) :
    Step g h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  apply Step.under
  intro safe
  obtain ⟨init,valid⟩ := Step.unpack first safe
  exact init.trans (projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) call (init.keeps safe) valid)

end RustM4.Configured.Absent.Forest
