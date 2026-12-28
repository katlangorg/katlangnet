import Proofs.M4.PositionRows
import Proofs.M4.LocalLinks

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

theorem domain_of {xs : Slice Key} {sys : signature.System} (rows : localKeys sys xs.val)
    (distinct : xs.val.Nodup) (room : (watching sys xs.val).length ≤ Usize.max) :
    ∃ d, signature.components.Domain.of sys xs = .ok d ∧
      Ownership.Aligned d.positions ∧ Formed sys xs.val d := by
  obtain ⟨pos,positions,ok,empty,absent⟩ := Ownership.empty Usize
  obtain ⟨t,guard,valid,blank,free⟩ := Ownership.empty Unit
  let it : Cursor Key := ⟨⟨xs,0⟩,0#usize⟩
  let v := alloc.vec.Vec.new Key
  have clear : Positioned pos v.val := by
    intro k j
    rw [←absent k 0#usize j]
    simp [v]
  have no : Lifting.Known t (watching sys v.val) := by
    intro k
    rw [←free k 0#usize ()]
    simp [v,watching]
  obtain ⟨p,g,l,record,safe,items,ready,seen,keys⟩ :=
    position_rows (it := it) (ks := xs.val) ok clear (by simp [empty,v]) (by simp [v,it])
      valid no (by simpa [blank] using room) (by simp [it,Rest]) rows
      (by simpa [v] using distinct) (by simp [v])
  simp [v] at items seen keys
  obtain ⟨z,run,final⟩ := collect_guards (it := ⟨xs,0⟩) (ks := xs.val) (v := v)
    ready seen (rest_start _) (by simp [v])
  refine ⟨⟨p,l,z⟩,?_,safe,keys,by simpa [v,localLinks] using final,items⟩
  simp only [it,v] at record run
  simp [signature.components.Domain.of,positions,guard,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,record,run]

end RustM4.Support
