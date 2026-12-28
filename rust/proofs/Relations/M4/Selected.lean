import Relations.M4.Sealed

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel

def capacity (g : graph.Graph) (s : signature.Selection) (e : signature.Equation) : Nat :=
  (targets s g e.reads.val []).length + 1

def pending (s : signature.Selection) :=
  s.system.equations.val.drop s.plans.val.length

structure Ready (s : signature.Selection) (g : graph.Graph) (env : scope.Scopes) : Prop where
  initial : s.plans.val.length ≤ s.system.equations.val.length
  uses : Reads s g
  reads : ∀ e ∈ s.system.equations.val, ∀ r ∈ e.reads.val, Bound s g r.reference
  size : s.answers.val.length = s.system.equations.val.length
  located : ∀ e ∈ s.system.equations.val, ∃ l, env.levels.val[e.owner.val]? = some l

def Prepared (s t : signature.Selection) (g : graph.Graph) (env : scope.Scopes) : Prop :=
  (∃ ps, t.plans.val = s.plans.val ++ ps ∧
    Plans s g env (pending s) (s.answers.val.drop s.plans.val.length) ps) ∧
  SealedFrom {s with plans := t.plans} t g env.start.val

end RustM4.Lifting
