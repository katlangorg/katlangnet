import Relations.M4.RegionGate
import Proofs.M4.Route

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel

theorem refusal_range (s : signature.Selection) (unit : Usize) :
    signature.Selection.refused s unit = .ok (blocked s unit) := by
  simp only [signature.Selection.refused, signature.Selection.impl.interrupted,
    signature.Selection.range, signature.Selection.turn, fetch, bind_ok, blocked,
    RustM2.deref_val]
  cases h : s.ranges.val[unit.val]? with
  | none => cases s.interrupted <;> simp [core.option.Option.is_some,core.option.Option.is_none]
  | some interval =>
    cases interval with
    | none => cases s.interrupted <;> simp [core.option.Option.is_some,core.option.Option.is_none]
    | some range =>
      obtain ⟨turn,first,last⟩ := range
      simp only [bind_ok,uncurry_apply_pair]
      cases (first != last) <;> cases s.interrupted <;> rfl

end RustM4.Lifting
