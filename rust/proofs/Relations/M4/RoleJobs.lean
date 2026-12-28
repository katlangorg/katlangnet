import Relations.M4.DotRoles
import Relations.M4.Children

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

abbrev Step := roles.Step
abbrev Jobs := List Step

def args (g : graph.Graph) (refs : References) (i : graph.Node) : roles.Argument :=
  ⟨argumentsOf g (callee g refs i),none,true,0#usize⟩

def rest (a : Option graph.Rows) (slots : roles.Argument) : Jobs :=
  match a with
  | none => []
  | some xs => [.Slot xs 0#usize slots]

def spawn (g : graph.Graph) (refs : References) (m : Inputs) (n : graph.Node)
    (mode : Role) : graph.Term → Jobs
  | .Call callee rows => [.Visit callee .Callable,.Slot rows 0#usize (args g refs callee)]
  | .Dot receiver _ _ rows fallback =>
    let term := (g.nodes.val[receiver.val]?.map graph.Expression.term).getD .Hole
    let choice := edge g refs m n receiver fallback rows term
    .Visit receiver choice.receiver :: .Visit fallback .Callable :: rest rows choice.args
  | .Grace inner _ _ => [.Visit inner mode]
  | .Capture _ | .List _ | .Select _ _ | .Unary _ _ | .Binary _ _ _ | .Comparison _ _ |
      .Spread _ _ => [.Children n 0#usize]
  | _ => []

def usesValue : Role → Bool
  | .Callable => false
  | _ => true

def placed (g : graph.Graph) (refs : References) (m : Inputs) (n : graph.Node)
    (term : graph.Term) (mode : Role) (u : Use) : Use :=
  {u with
    role := mode
    callee := if bare term then callee g refs n else u.callee
    marker := m.marker n
    blocked := bare term && usesValue mode && m.missing n
    miss_guard := match term with
      | .Dot receiver _ _ rows fallback =>
        let value := (g.nodes.val[receiver.val]?.map graph.Expression.term).getD .Hole
        (edge g refs m n receiver fallback rows value).guard
      | _ => u.miss_guard
    decisive := match term with
      | .Dot receiver _ _ rows fallback =>
        let value := (g.nodes.val[receiver.val]?.map graph.Expression.term).getD .Hole
        (edge g refs m n receiver fallback rows value).decisive
      | _ => u.decisive}

structure Updated (g : graph.Graph) (refs : References) (m : Inputs)
    (s : signature.System) (n : graph.Node) (term : graph.Term) (mode : Role)
    (t : signature.System) : Prop where
  use : ∃ u, s.uses.val[n.val]? = some u ∧
    t.uses.val = s.uses.val.set n.val (placed g refs m n term mode u)
  stable : t = {s with uses := t.uses}

def nextSlot (g : graph.Graph) (refs : References) (m : Inputs) (a : roles.Argument)
    (n : graph.Node) (term : graph.Term) (j : Usize) : roles.Argument :=
  {a with index := j, known := a.known && !spreads g refs m n term (argument a.kind a.index.val a.known a.guard)}

end RustM4.Roles
