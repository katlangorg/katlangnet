import Generated.KatlangKernel

/-! Partial correctness for an actual return from an extracted Rust
function. These rules also apply to loops whose result type includes
the updated state. They make no termination assumption. -/

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel

variable {α : Type}

def Returns (P : α → Prop) (r : Result α) : Prop :=
  ∀ a, r = .ok a → P a

section
open Lean.Order Aeneas.Data.Coinductive
unseal Result

theorem returns_admissible (P : α → Prop) : admissible (Returns P) := by
  intro c hc h a eq
  have mem : c (.ok a) := ITree.csup_ret_mem hc eq
  exact h _ mem a rfl
end

theorem frame_at {α β : Type} (arg : α) (P : β → Prop) :
    Lean.Order.admissible (fun f : α → Result β => Returns P (f arg)) :=
  Lean.Order.admissible_apply (fun _ m => Returns P m) arg (returns_admissible P)

scoped macro "frame_admissible" : tactic => `(tactic|
  ( (repeat' apply Aeneas.DspecInduction.curry_admissible)
    (repeat' first | exact frame_at _ _ | (apply Lean.Order.admissible_pi; intro)) ))

private theorem pair {α β : Type} {P : α × β → Prop} (h : ∀ a b, P (a,b)) :
    ∀ x, P x := fun ⟨a,b⟩ => h a b

scoped macro "port_arg" : tactic => `(tactic|
  first | (apply pair; intro; intro) | intro)

end RustM4.Access.Root
