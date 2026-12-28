import Relations.M4.RolePaths

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

/-- All occurrences are logged, even when two of them would contribute
an identical equation edge. Last writes to the same slot retain every
other slot. -/
inductive Weave (g : graph.Graph) (refs : References) (m : Inputs) :
    signature.System → List Read → signature.System → Prop
  | nil {s} : Weave g refs m s [] s
  | step {n : graph.Node} {mode xs s t z} {e : graph.Expression}
      (ready : Present g refs n) (here : g.nodes.val[n.val]? = some e)
      (edit : Updated g refs m s n e.term mode t)
      (next : Weave g refs m t xs z) : Weave g refs m s ((n,mode)::xs) z

def Safe (g : graph.Graph) (s : signature.System) : Prop :=
  g.nodes.val.length ≤ s.uses.val.length ∧ g.bodies.val.length ≤ s.signatures.val.length ∧
  ∀ n : graph.Node, n.val < g.nodes.val.length → Equations.Keyed s n

def Small (xs : List Read) : Prop := ∀ n k, (n,Role.Guarded k) ∈ xs → k.val < Usize.max

end RustM4.Roles
