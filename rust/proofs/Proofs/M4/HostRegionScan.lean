import Proofs.M4.HostAllowance
import Proofs.M4.RegionScope

/-! A cache lookup walks a prefix of the incoming path. Even a
lookup that reuses a stored key can inspect the whole prefix. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2

variable {c : Chains} {s : admission.order.Order} {names : Slice graph.Name}
    {path : Path} {k r : Usize} {m t : Meter}

theorem scan (code : Coded c.slots.val k path)
    (call : admission.aliases.Chains.region_loop c s names m k 0#usize = .ok (t,r)) :
    Pays m t (names.val.length * path.length) 0 := by
  induction path generalizing m k with
  | nil =>
    cases code
    rw [admission.aliases.Chains.region_loop] at call
    simp at call
    obtain ⟨rfl,_⟩ := call
    simp only [List.length_nil,Nat.mul_zero]
    exact Pays.zero _
  | cons i path ih =>
    cases code with
    | @cons _ up _ _ j read num tail =>
      have nz : (k != 0#usize) = true := by
        rw [bne_iff_ne]
        intro zero
        simp [zero] at num
      have low : (core.num.Usize.saturating_sub k 1#usize).val = j := by
        simp [RustM3.sub_val,num]
      rw [admission.aliases.Chains.region_loop] at call
      simp only [nz,↓reduceIte,lift,bind_ok,fetch,deref_val,low,read] at call
      obtain ⟨⟨_,w⟩,pay,call⟩ := returned call
      obtain ⟨b,_,call⟩ := returned call
      have first : Pays m w names.val.length 0 := by simpa using spend pay
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
      cases b
      · exact first.trans (ih tail call)
      rw [ite_eq_left rfl,admission.aliases.Chains.region_loop] at call
      simp at call
      obtain ⟨rfl,_⟩ := call
      exact first.increase (Nat.le_add_right _ _) le_rfl

theorem region (code : Coded c.slots.val k path)
    (call : admission.aliases.Chains.region c s names k m = .ok (r,t)) :
    Pays m t (names.val.length * path.length) 0 := by
  unfold admission.aliases.Chains.region at call
  obtain ⟨b,_,call⟩ := returned call
  cases b
  · obtain ⟨⟨_,_⟩,go,call⟩ := returned call
    cases Result.ok_injective call
    exact scan code go
  cases Result.ok_injective call
  exact (Pays.zero _).increase (Nat.zero_le _) le_rfl

end RustM4.HostRules.Allowance
