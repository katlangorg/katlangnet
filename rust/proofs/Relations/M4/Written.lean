import Generated.KatlangKernel

/-! Independent representation contracts for the written part of a program.
Indices are measured from a document's reserved intervals. A branch header
contains no computed source range. Its three locations come from the parser. -/

namespace RustM4

open Aeneas.Std katlang_kernel

def Fits (r : lower.Region) (b : raw.Clause) : Prop :=
  r.bodies.val + b.body.val ≤ Usize.max ∧
  r.patterns.val + b.parameters.val ≤ Usize.max

def WrittenArm (r : lower.Region) (b : raw.Clause) (a : graph.Arm) : Prop :=
  a.body.val = r.bodies.val + b.body.val ∧
  a.patterns.val = r.patterns.val + b.parameters.val ∧
  a.name = some ⟨r.unit, b.name⟩ ∧ a.head = some ⟨r.unit, b.head⟩ ∧
  a.extent = some ⟨r.unit, b.extent⟩ ∧ a.recovered = b.recovered

/-- An injective field layout for finite lexical records. The leading bit
is independent even on zero. No arithmetic or host parsing is modeled. -/
def FiniteRecord (negative : Bool) (coefficient quantum : Nat) (stored : U128) : Prop :=
  stored.val = (if negative then 2^127 else 0) + quantum * 2^113 + coefficient

def Representable (c q : Nat) : Prop := c < 10^34 ∧ q ≤ 12287

def SameWrittenNumber (a b : graph.Number) : Prop := a.val = b.val

end RustM4
