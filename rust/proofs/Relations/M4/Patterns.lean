import Generated.KatlangKernel

/-! Written order of a forest of pattern heads. Grouping edges descend
into exactly the recorded arena vector. Each node precedes its children,
and all its children precede the next sibling. -/

namespace RustM4.Patterns

open Aeneas.Std katlang_kernel

def child (p : graph.Pattern) : Option graph.Patterns :=
  match p.kind with
  | .Sequence a | .List a | .Unpack a => some a
  | .Bind _ | .Number _ | .Text _ | .Boolean _ => none

def Contents (g : graph.Graph) (atList : Option graph.Patterns) (xs : List graph.Pattern) : Prop :=
  match atList with
  | none => xs = []
  | some id => ∃ v, g.patterns.val[id.val]? = some v ∧ v.val = xs

inductive Expansion (g : graph.Graph) : List graph.Pattern → List graph.Pattern → Prop where
  | empty : Expansion g [] []
  | node {p ps children below rest} : Contents g (child p) children →
      Expansion g children below → Expansion g ps rest →
      Expansion g (p::ps) (p::(below++rest))

def capture (p : graph.Pattern) : Option graph.Name :=
  match p.kind with
  | .Bind b => some b.name
  | _ => none

def binders (ps : List graph.Pattern) := (ps.filterMap capture).eraseDups

end RustM4.Patterns
