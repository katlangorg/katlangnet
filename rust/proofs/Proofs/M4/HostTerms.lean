import Proofs.M4.HostFold

namespace RustM4.Host.Bounds

open Aeneas.Std katlang_kernel

theorem expression (g : graph.Graph) (count : Usize) (t : graph.Term) :
    ∃ b, host.bounds.expression g t count = .ok b ∧ (b = true ↔ Term g count.val t) := by
  cases t
  case Dot a n site args b =>
    cases args <;> simp [host.bounds.expression,Term,UScalar.lt_equiv]
    all_goals split_ifs <;> simp_all
    omega
  all_goals simp [host.bounds.expression,Term,UScalar.lt_equiv]
  all_goals split <;> simp_all
  all_goals omega

end RustM4.Host.Bounds
