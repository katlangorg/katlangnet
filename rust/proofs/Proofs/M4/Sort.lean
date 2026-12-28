import Proofs.M4.Blocks

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {v : Vec Requirement} {n width : Usize}

private theorem sort_pass (g : graph.Graph) (len : n.val = v.val.length)
    (positive : 0 < width.val) :
    ∃ z, exposure.settle.sort_loop0 g v n width = .ok z ∧ Ordered g width.val v.val z.val := by
  generalize e : n.val - width.val = k
  induction k using Nat.strong_induction_on generalizing v width with
  | ind k ih =>
    rw [exposure.settle.sort_loop0]
    by_cases active : width.val < n.val
    · obtain ⟨u,ys,run,eq,rest⟩ := blocks (i := 0#usize) (out := alloc.vec.Vec.new _)
        g len positive (by simp) (by simp)
      simp at eq rest
      subst ys
      have length := rest.perm.length_eq
      let w := core.num.Usize.saturating_add width width
      have lim := v.property
      have next : w.val = min Usize.max (width.val+width.val) := Structural.saturated _ _
      obtain ⟨z,go,ordered⟩ := ih (n.val-w.val) (by omega) (v := u) (width := w)
        (by omega) (by omega) rfl
      refine ⟨z,?_,.step (by omega) rest ?_⟩
      · simp [UScalar.lt_equiv,active,run,lift];exact go
      by_cases fits : width.val + width.val ≤ Usize.max
      · rwa [←show w.val = width.val + width.val by omega]
      have full : ¬w.val < n.val := by omega
      rw [exposure.settle.sort_loop0] at go
      simp [UScalar.lt_equiv,full] at go
      subst z
      exact .done (by omega)
    exact ⟨v,by simp [UScalar.lt_equiv,active],.done (by omega)⟩

theorem sort (g : graph.Graph) (v : Vec Requirement) :
    ∃ z, exposure.settle.sort g v = .ok z ∧ Ordered g 1 v.val z.val ∧ z.val.Perm v.val := by
  obtain ⟨z,run,sorted⟩ := sort_pass (v := v) (width := 1#usize) (n := alloc.vec.Vec.len v)
    g (by simp) (by simp)
  exact ⟨z,run,sorted,sorted.perm⟩

end RustM4.Access
