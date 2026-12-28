import Proofs.M4.RootSlot
import Proofs.M4.Setup

/-! Recover the exact capacity used by a completed initialization. In
particular, setup's forward proof needs room for four slots per body.
This condition follows from the actual return of the constructor. -/

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel RustM2

variable {it : Cursor graph.Algorithm} {algs : List graph.Algorithm} {f z : Flow}

theorem one_slot {k : Slot} {tag : exposure.Filter}
    (call : exposure.Flow.slot f tag = .ok (k,z)) :
    z.sets.val.length = f.sets.val.length + 1 := by
  unfold exposure.Flow.slot at call
  obtain ⟨_,push,done⟩ := returned call
  cases Result.ok_injective done
  simp [appended push]

private theorem extra (tail : Rest it.iter algs) (bound : it.count.val + algs.length ≤ Usize.max)
    (call : exposure.Flow.new_loop1 it f = .ok z) :
    z.sets.val.length = f.sets.val.length + 3 * algs.length := by
  induction algs generalizing it f with
  | nil =>
    rw [exposure.Flow.new_loop1,last tail] at call
    simp at call
    subst z
    simp
  | cons a xs ih =>
    obtain ⟨j,get,rest,count⟩ := advance tail bound
    rw [exposure.Flow.new_loop1,get,bind_ok] at call
    obtain ⟨⟨_,s⟩,one,call⟩ := returned call
    obtain ⟨⟨_,t⟩,two,call⟩ := returned call
    obtain ⟨⟨_,u⟩,three,call⟩ := returned call
    obtain ⟨w,_,call⟩ := returned call
    simp only [List.length_cons] at bound ⊢
    have size := ih (f := {u with places := w}) rest (by omega) call
    rw [size]
    simp only [one_slot three,one_slot two,one_slot one]
    omega

private theorem both (tail : Rest it.iter algs) (bound : it.count.val + algs.length ≤ Usize.max)
    (empty : f.sets.val = []) {middle : Flow}
    (first : exposure.Flow.new_loop0 it f = .ok middle)
    (lastStep : exposure.Flow.new_loop1 it middle = .ok z) :
    4 * algs.length ≤ Usize.max := by
  obtain ⟨_,run,ps,app,base⟩ := first_slots (f := f) tail bound (by simp only [empty,List.length_nil]; omega)
  cases Result.ok_injective (first.symm.trans run)
  have size := extra tail bound lastStep
  have fit : z.sets.val.length ≤ Usize.max := by simp
  simp only [app,empty,List.nil_append,base.1] at size
  omega

theorem capacity {g : graph.Graph} {s : scope.Scopes} {m : budget.Meter}
    (created : exposure.Flow.new g s m = .ok f) : 4 * g.bodies.val.length ≤ Usize.max := by
  unfold exposure.Flow.new at created
  obtain ⟨_,_,h⟩ := returned created
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  let it : Cursor graph.Algorithm := ⟨⟨alloc.vec.Vec.deref g.bodies,0⟩,0#usize⟩
  have rest : Rest it.iter g.bodies.val := by simp [Rest,it]
  have bound : it.count.val + g.bodies.val.length ≤ Usize.max := by simp [it]
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at h
  obtain ⟨_,first,lastStep⟩ := returned h
  exact both rest bound rfl first lastStep

end RustM4.Access.Root
