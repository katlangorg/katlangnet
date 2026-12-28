import Proofs.M4.ScanFrame

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {c : Inspection} {w t : Walk} {path : Trail} {xs : Jobs}
variable {f : Frame} {prior : Nat} {e : Arc} {extra : Usize}

theorem size_bound {d} (memo : Memo d w path) : w.heights.val.length ≤ d.nodes.length := by
  obtain ⟨ys,one,sub,size,_⟩ := memo.registered
  rw [←size]
  exact one.length_le_of_subset (fun {_} => sub _)

theorem vertex {p cost} (v : Vertex c w path xs p cost) :
    Finished c w path xs p cost.prior.val cost.nearest none := by
  generalize len : space c w = k
  induction k using Nat.strong_induction_on generalizing w path xs p cost with
  | ind k ih =>
    rcases vertex_step v with done|⟨t,a,step,keep,grew,root,active,wrap⟩
    · exact done
    have room : space c t < k := by
      have := size_bound active.valid.memo
      unfold space at len ⊢
      omega
    have call : SolvedUpTo c k := fun {_ _ _ _ _} lt child => ih _ lt child rfl
    subst p
    exact Finished.back step keep wrap (scan call room active)

end RustM4.Structural
