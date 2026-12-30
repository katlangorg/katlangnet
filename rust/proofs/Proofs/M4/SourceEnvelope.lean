import Proofs.M4.HostMeasure
import Proofs.M4.Iteration
import Proofs.Unicode

/-! The source-size verdict for arbitrary policies. The cap is in
bytes, while the two graph measures count nodes and edges. The
divided cap is below both machine maxima, so saturation cannot hide
an excess. Cancellation at entry takes precedence. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel HostRules.Cost

def bytes (p : budget.Policy) := min p.envelope.val 1073741824

abbrev Excess (g : graph.Graph) (p : budget.Policy) : Prop :=
  bytes p / 32 < HostRules.nodeUnits g ∨ bytes p / 8 < HostRules.linkUnits g

private theorem capped {p : budget.Policy} {b : Usize}
    (call : budget.min p.envelope budget.MAX_BYTES = .ok b) :
    b.val = bytes p := by
  rw [budget.min] at call
  split at call <;> cases Result.ok_injective call <;>
    simp [bytes,budget.MAX_BYTES,UScalar.lt_equiv] at * <;> omega

private theorem thresholds {p : budget.Policy} {b : Usize} {s : budget.Size} {g : graph.Graph}
    (limit : budget.min p.envelope budget.MAX_BYTES = .ok b)
    (nodes : s.nodes.val = min Usize.max (HostRules.nodeUnits g))
    (links : s.edges.val = min Usize.max (HostRules.linkUnits g)) :
    ∃ x y, b / 32#usize = Result.ok x ∧ b / 8#usize = Result.ok y ∧
      (s.nodes > x ↔ bytes p / 32 < HostRules.nodeUnits g) ∧
      (s.edges > y ↔ bytes p / 8 < HostRules.linkUnits g) := by
  obtain ⟨x,one,hx⟩ := RustBinder.total (Usize.div_spec b (y := 32#usize) (by simp))
  obtain ⟨y,two,hy⟩ := RustBinder.total (Usize.div_spec b (y := 8#usize) (by simp))
  have bound : bytes p ≤ 1073741824 := min_le_right _ _
  have wide := RustM3.spaceForSource
  refine ⟨x,y,one,two,?_,?_⟩ <;>
    simp [UScalar.lt_equiv,hx,hy,capped limit,nodes,links] <;> omega

set_option maxHeartbeats 850000 in
theorem initial_stop {g : graph.Graph} {p : budget.Policy} {m : budget.Meter}
    (start : budget.Meter.new g p = .ok m) :
    m.failure = if p.cancel_at = some 0#usize then some .Cancelled
      else if Excess g p then some .Source else none := by
  obtain ⟨s,size,nodes,links⟩ := measure g
  rw [budget.Meter.new,size,bind_ok,budget.Meter.sized] at start
  obtain ⟨b,limit,start⟩ := returned start
  simp only [lift,bind_ok] at start
  obtain ⟨⟨_,failure⟩,test,start⟩ := returned start
  simp only [Aeneas.Std.uncurry] at start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  obtain ⟨x,y,one,two,hx,hy⟩ := thresholds limit nodes links
  change failure = _
  unfold Excess
  cases cancel : p.cancel_at with
  | none =>
    rw [cancel] at test
    simp only [one,two,bind_ok,hx,hy] at test
    split_ifs at test ⊢ <;> simp_all
  | some i =>
    rw [cancel] at test
    cases h : i.val with
    | zero =>
      have eq : i = 0#usize := UScalar.eq_of_val_eq h
      subst i
      simp at test
      simp [test]
    | succ k =>
      have ne : i ≠ 0#usize := fun e => by simp [e] at h
      simp only [h,one,two,bind_ok,hx,hy] at test
      split_ifs at test ⊢ <;> simp_all

end RustM4.Configured
