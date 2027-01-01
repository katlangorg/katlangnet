import Relations.Context
import Relations.Contract
import Relations.M4.RequiredViews

/-! The example programs require enough nesting room to parse. The
two analysis entry points use the same empty operation slice and
standard budget. This part is independent of pending selections. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

def Supports : Prop :=
  ∀ text keep errors links, Required.SupportCase text keep errors links →
    ∀ (cap : Usize) (profile : reader.Profile), 13 ≤ RustM3.Grammar.ceiling profile →
      ∃ t : RustM3.Units, ∃ a,
      t.val = RustM2.Encoding.units text ∧ analyze t cap profile = .ok a ∧
        Required.SupportDecision a keep errors links

theorem standard (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    {ops : Slice prelude.Operation} (empty : ops.val = []) :
    analyze t cap profile = with_modules t cap profile ops ⟨1073741824#usize,none⟩ none := by
  let blank : Slice prelude.Operation := Array.to_slice (Aeneas.Std.Array.empty prelude.Operation)
  have eq : ops = blank := by apply Slice.ext; exact empty
  rw [eq]
  simp only [analyze,lift,bind_ok,katlang_kernel.process,with_policy,budget.Policy.standard,
    budget.MAX_BYTES,blank]

end RustM4.Configured
