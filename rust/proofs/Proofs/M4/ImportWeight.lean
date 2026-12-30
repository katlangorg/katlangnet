import Proofs.M4.ImportClosure
import Proofs.M4.Weights

/-! The cached charge is the saturated sum of text lengths over the
distinct units recorded by the production closure walk. Missing records
are excluded by the source history, including in child closures. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire RustM2

def textLength (m : modules.source.Modules) (j : graph.Unit) :=
  (m.sources.val[j.val - 1]?.map fun s => s.text.val.length).getD 0

structure Resolved (m : modules.source.Modules) (u : graph.Unit) (s : modules.source.Source)
    (v : Vec graph.Unit) (weight : Usize) : Prop extends Closure m v.val where
  members : ∀ i, i ∈ v.val ↔ i = u ∨ Contributes m s.imports.val i
  amount : weight.val = min Usize.max (v.val.map (textLength m)).sum

variable {m : modules.source.Modules} {u : graph.Unit} {s : modules.source.Source}
    {xs : List graph.Unit} {it : Iter graph.Unit}

private theorem measure (rest : Rest it xs) (known : ∀ i ∈ xs, Present m i) (w : Usize) :
    ∃ k, cache.closure_length_loop it m w = .ok k ∧
      k.val = min Usize.max (w.val + (xs.map (textLength m)).sum) := by
  induction xs generalizing it w with
  | nil =>
    exact ⟨w,by rw [cache.closure_length_loop,exhausted rest,bind_ok,uncurry_apply_pair],
      by simp [Usize.max,Usize.numBits]; exact Nat.le_sub_one_of_lt w.hBounds⟩
  | cons j xs ih =>
    obtain ⟨cursor,get,tail⟩ := more rest
    obtain ⟨t,record⟩ := known j (by simp)
    obtain ⟨k,run,cost⟩ := ih tail (fun i h => known i (List.mem_cons_of_mem _ h))
      (core.num.Usize.saturating_add w (alloc.vec.Vec.len t.text))
    refine ⟨k,?_,?_⟩
    · rw [cache.closure_length_loop,get,bind_ok,uncurry_apply_pair]
      simp only [lookup record,lift,bind_ok,run]
    have len : textLength m j = t.text.val.length := by simp [textLength,record.2]
    rw [cost,Structural.saturated,List.map_cons,List.sum_cons,len]
    have length : (alloc.vec.Vec.len t.text).val = t.text.val.length := by simp
    rw [length]
    omega

theorem resolve (space : m.sources.val.length < Usize.max) (entry : Recorded m u s)
    (ready : ChildrenReady m s.imports.val) :
    ∃ v weight, cache.resolved m u = .ok (v,weight) ∧ Resolved m u s v weight := by
  obtain ⟨k,w,a,make,put,push,b,run,good,all⟩ := collect space entry ready
  have reads := rest_start (alloc.vec.Vec.deref b)
  rw [deref_val] at reads
  obtain ⟨weight,total,cost⟩ := measure reads good.recorded 0#usize
  refine ⟨b,weight,?_,good,all,by simpa using cost⟩
  simp only [cache.resolved,make,put,push,lookup entry,core.slice.Slice.iter,
    bind_ok,uncurry_apply_pair,run,cache.closure_length,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,total]

end RustM4.SourceImage.Imported
