import Relations.M4.Frames

/-! A declaration is appended at the end of one particular list.
The other lists are compared in order, even when they are unreachable.
Selected signatures may only be changed on as-yet unclassified shells. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel

def Appends (g h : graph.Graph) (owner : graph.Instance) (ms : List graph.Member) : Prop :=
  ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a →
    ∃ b, h.bodies.val[i.val]? = some b ∧
      b.properties.val = a.properties.val ++ (if i = owner then ms else [])

def Classified (g h : graph.Graph) : Prop :=
  ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a → a.kind ≠ .Inferred →
    ∃ b, h.bodies.val[i.val]? = some b ∧ SameHead a b

def Fresh (g : graph.Graph) (xs : List Nat) : Prop :=
  ∀ n ∈ xs, ∃ a, g.bodies.val[n]? = some a ∧ a.kind = .Inferred ∧ a.arms.val = []

end RustM4.Lowering
