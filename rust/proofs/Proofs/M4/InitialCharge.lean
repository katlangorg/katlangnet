import Proofs.M4.HostMeasure

/-! Initial metering for arbitrary source policies. A cancellation at
zero takes priority over a refusal for source size. Computing the caps
itself always returns, even if an intermediate product saturates. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel HostRules.Cost

private theorem smaller (x y : Usize) : ∃ z, budget.min x y = .ok z := by
  rw [budget.min]
  split <;> exact ⟨_,rfl⟩

private theorem divide (x y : Usize) (nonzero : y.val ≠ 0) : ∃ z, x / y = Result.ok z := by
  obtain ⟨z,run,_⟩ := RustBinder.total (Usize.div_spec x (y := y) nonzero)
  exact ⟨z,run⟩

set_option maxHeartbeats 1300000 in
theorem meter (g : graph.Graph) (p : budget.Policy) :
    ∃ m, budget.Meter.new g p = .ok m ∧ m.cancel_at = p.cancel_at ∧
      (m.failure = some .Cancelled ↔ p.cancel_at = some 0#usize) := by
  obtain ⟨s,size,_,_⟩ := measure g
  obtain ⟨bytes,limit⟩ := smaller p.envelope budget.MAX_BYTES
  let n := core.num.Usize.saturating_add s.nodes s.edges
  obtain ⟨x,nodes⟩ := divide bytes 32#usize (by simp)
  obtain ⟨y,edges⟩ := divide bytes 8#usize (by simp)
  obtain ⟨_,work,_⟩ := scaled n 1024#usize
  obtain ⟨_,reads,_⟩ := scaled n 4096#usize
  obtain ⟨a,alloc⟩ := divide bytes 1024#usize (by simp)
  obtain ⟨b,entries,_⟩ := scaled n 128#usize
  obtain ⟨_,cap⟩ := smaller a (core.num.Usize.saturating_add b 4096#usize)
  obtain ⟨_,storage⟩ := divide bytes 64#usize (by simp)
  dsimp only [n] at work reads entries
  simp only [budget.Meter.new,size,bind_ok,budget.Meter.sized,limit,lift,work,reads,alloc,
    entries,storage,cap,nodes,edges]
  cases cancel : p.cancel_at with
  | none =>
    split_ifs <;> simp [uncurry_apply_pair]
  | some i =>
    by_cases start : i.val = 0
    · have eq : i = 0#usize := UScalar.eq_of_val_eq start
      subst i
      simp
    · have ne : i ≠ 0#usize := by rintro rfl;exact start rfl
      cases h : i.val with
      | zero => contradiction
      | succ k =>
        split_ifs <;> simp [ne]

end RustM4.Configured
