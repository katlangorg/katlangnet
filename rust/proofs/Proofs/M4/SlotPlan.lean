import Relations.M4.SlotPlan
import Proofs.M4.Iteration

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {it : Cursor graph.Algorithm} {algs : List graph.Algorithm} {f : Flow}

def blank (k : exposure.Filter) : Port := ⟨k,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

theorem slot (f : Flow) (k : exposure.Filter) (space : f.sets.val.length < Usize.max) :
    ∃ i, ∃ v : Vec Port, exposure.Flow.slot f k = .ok (i,{f with sets := v}) ∧
      i.val = f.sets.val.length ∧ v.val = f.sets.val ++ [blank k] := by
  obtain ⟨v,push,eq⟩ := RustM2.push f.sets (blank k) space
  unfold blank at push
  exact ⟨alloc.vec.Vec.len f.sets,v,by simp [exposure.Flow.slot,push],by simp,eq⟩

theorem first_slots (tail : Rest it.iter algs) (bound : it.count.val + algs.length ≤ Usize.max)
    (room : f.sets.val.length + algs.length ≤ Usize.max) :
    ∃ v : Vec Port, exposure.Flow.new_loop0 it f = .ok {f with sets := v} ∧
      ∃ ps, v.val = f.sets.val ++ ps ∧ FirstSlots ps it.count.val algs.length := by
  induction algs generalizing it f with
  | nil =>
    exact ⟨f.sets,by rw [exposure.Flow.new_loop0,last tail];simp,[],by simp,
      rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨j,get,rest,count⟩ := advance tail bound
    simp only [List.length_cons] at room bound
    obtain ⟨_,v,add,_,eq⟩ := slot f (.Outside it.count) (by omega)
    obtain ⟨w,run,ps,out,size,cells⟩ :=
      ih (f := {f with sets := v}) rest (by omega) (by simp [eq];omega)
    refine ⟨w,?_,blank (.Outside it.count)::ps,by simp [out,eq],by simp [size],?_⟩
    · rw [exposure.Flow.new_loop0,get,bind_ok]
      simp [add]
      exact run
    intro k hk
    cases k with
    | zero => exact ⟨it.count,_,by simp,rfl,rfl,rfl,rfl⟩
    | succ k =>
      obtain ⟨i,p,loc,atCell,inside⟩ := cells k (by simpa using hk)
      exact ⟨i,p,by omega,atCell,inside⟩

end RustM4.Access
