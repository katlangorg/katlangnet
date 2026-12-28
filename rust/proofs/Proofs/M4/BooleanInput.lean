import Generated.KatlangKernel

/-! The boolean bit is an operand of the host request. Keeping it is
necessary even in a body whose output will never be evaluated. -/

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel

theorem boolean_input (g : graph.Graph) (b : Bool) :
    host.term g (.Boolean b) = .ok (.Boolean b,g) := by
  cases b <;> simp [host.term]

end RustM4.Host.Input
