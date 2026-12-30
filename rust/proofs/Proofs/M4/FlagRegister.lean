import Proofs.M4.FlagReaders

/-! Each successful registration consumes one occurrence, whether
it allocates a new reader list or finds an old one. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

variable {r : scope.Index Usize} {vs : Uses} {c : Clause}

theorem Readers.write {k : Usize} (prior : Readers r vs)
    (low : k.val < vs.val.length) (n : graph.Node)
    (room : total width vs.val < Usize.max) :
    ∃ ys, alloc.vec.Vec.push vs.val[k.val] n = .ok ys ∧
      Readers r (RustM3.write vs k ys) ∧
      total width (RustM3.write vs k ys).val = total width vs.val + 1 := by
  have pay := at_most_total width (List.getElem_mem low)
  obtain ⟨ys,push,add⟩ := RustM2.push vs.val[k.val] n (pay.trans_lt room)
  have size : (RustM3.write vs k ys).val.length = vs.val.length := by simp [RustM3.write_val]
  refine ⟨ys,push,⟨prior.valid,prior.size.trans size.symm,?_,prior.unique⟩,?_⟩
  · rw [size]
    exact prior.inside
  have delta := change_total width (List.getElem?_eq_getElem low) ys
  have more : width ys = width vs.val[k.val] + 1 := by simp [width,add]
  rw [RustM3.write_val]
  omega

theorem Readers.register (prior : Readers c.readers c.uses) (region word n : Usize)
    (slots : c.uses.val.length < Usize.max) (room : total width c.uses.val < Usize.max) :
    ∃ t, Clause.register c region word n = .ok t ∧
      Readers t.readers t.uses ∧ t.uses.val.length ≤ c.uses.val.length + 1 ∧
      total width t.uses.val = total width c.uses.val + 1 ∧
      t.work = c.work ∧ t.sources = c.sources ∧ t.reached = c.reached := by
  obtain ⟨fresh,u,xs,k,inserted,added,read,valid,low,size,equal⟩ :=
    prior.prepare region word slots
  obtain ⟨ys,push,ok,more⟩ := valid.write (k := k) low n (by rwa [equal])
  have cell : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice (Vec graph.Node)) xs.slice k =
      .ok (xs.val[k.val]?,xs.slice.set_opt k) := RustM3.update _ _
  refine ⟨{c with readers := u, uses := RustM3.write xs k ys},?_,ok,?_,?_,rfl,rfl,rfl⟩
  · simp only [Clause.register,inserted,bind_ok,uncurry_apply_pair,added,read,lift,
      alloc.vec.Vec.deref_mut,cell,List.getElem?_eq_getElem low,push]
    rfl
  · change (RustM3.write xs k ys).val.length ≤ _
    rwa [RustM3.write_val,List.length_set]
  exact more.trans (by rw [equal])

end RustM4.FixedMiss
