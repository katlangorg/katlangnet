import Relations.M4.WrittenRows
import Relations.M4.Directory

/-! The two outer namespaces. Spelling and arities of the native
declarations are separate from membership in these two levels. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def Bare (g : graph.Graph) (id : graph.Instance) (a : graph.Algorithm) : Prop :=
  g.bodies.val[id.val]? = some a ∧ containsRows g a.output [] ∧
  ∃ costs, List.Forall₂ (HolderCost g) a.properties.val costs ∧ costs.sum = 0

structure Outer (g : graph.Graph) (p : prelude.Prelude) (base math : graph.Algorithm) : Prop where
  separate : p.owner ≠ p.math
  heads : NamesAt g 0#usize []
  bindings : Bare g p.owner base
  module : Bare g p.math math
  space : base.properties.val.length + math.properties.val.length ≤ Usize.max

def membersOf (g : graph.Graph) (a : graph.Algorithm) :=
  a.properties.val.filterMap (declared g)

def namespaces (g : graph.Graph) (p : prelude.Prelude) (base math : graph.Algorithm)
    (t : scope.Index graph.Member) : Prop :=
  ∀ i n, Exact t i n ((pick p.owner i n (membersOf g base)).or (pick p.math i n (membersOf g math)))

def rankOf (p : prelude.Prelude) (i : graph.Instance) : Nat := if i = p.math then 1 else 0

end RustM4.Ownership
