import Proofs.M4.MemberEdges

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

theorem doubled (n : Usize) (lt : n.val * 2 ≤ Usize.max) :
    ∃ k, budget.scale n 2#usize = .ok k ∧ k.val = n.val * 2 := by
  obtain ⟨k,run,eq⟩ := RustBinder.total (Usize.mul_spec (x := n) (y := 2#usize) (by simpa using lt))
  change UScalar.mul n 2#usize = .ok k at run
  have times : Usize.checked_mul n 2#usize = some k := by
    simp only [Usize.checked_mul,core.num.checked_mul_UScalar,run]
    rfl
  exact ⟨k,by simp [budget.scale,lift,times],by simpa using eq⟩

theorem last_number {a : graph.Algorithm} {ms : List Arc} {c : Usize}
    (size : a.properties.val.length = ms.length)
    (room : (contents a ms).length ≤ Usize.max) (payloadSize : c.val = (payload a).length) :
    (core.num.Usize.saturating_add (core.num.Usize.saturating_add
      (alloc.vec.Vec.len a.properties) c) 1#usize).val = (contents a ms).length := by
  simp only [contents,List.length_cons,List.length_append] at room ⊢
  have inner := RustM3.add_val (alloc.vec.Vec.len a.properties) c (by simp [size,payloadSize];omega)
  rw [RustM3.add_val _ _ (by rw [inner];simp [size,payloadSize];omega),inner]
  simp [size,payloadSize]

end RustM4.Structural
