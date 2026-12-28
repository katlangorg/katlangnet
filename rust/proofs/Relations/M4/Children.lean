import Relations.M4.ScopeTasks

/-! Child positions before rewriting. An argument index is local to the
argument list. The edge after a receiver is the fallback reference. It
does not consume the first argument index. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

abbrev Child := graph.Node × walk.Position
abbrev Address := graph.Node × Sum Nat walk.Position

def address (x : Child) : Address :=
  match x.2 with
  | .Argument i => (x.1,.inl i.val)
  | p => (x.1,.inr p)

def tagged (p : walk.Position) (n : graph.Node) : Address := (n,.inr p)

def arguments (xs : List graph.Node) : List Address :=
  xs.zipIdx.map fun x => (x.1,.inl x.2)

def children (g : graph.Graph) : graph.Term → Option (List Address)
  | .Number _ | .Text _ _ | .Boolean _ | .Empty | .Read _ | .Parameter _ | .Hole | .Block _ =>
      some []
  | .Grace n _ _ => some [tagged .Grace n]
  | .Capture r | .List r => g.rows.val[r.val]?.map fun v => v.val.map (tagged .Item)
  | .Call n r => g.rows.val[r.val]?.map fun v => tagged .Callee n :: arguments v.val
  | .Dot n _ _ none k => some [tagged .Receiver n, tagged .Fallback k]
  | .Dot n _ _ (some r) k => g.rows.val[r.val]?.map fun v =>
      tagged .Receiver n :: tagged .Fallback k :: arguments v.val
  | .Select n r => g.rows.val[r.val]?.map fun v => tagged .Selected n :: v.val.map (tagged .Selector)
  | .Spread n _ => some [tagged .Expanded n]
  | .Unary _ n => some [tagged .Operand n]
  | .Binary _ a b => some [tagged .Operand a, tagged .Operand b]
  | .Comparison n k => g.links.val[k.val]?.map fun ls =>
      tagged .Operand n :: ls.val.map fun l => tagged .Operand l.operand

def below (p : prelude.Prelude) (n : graph.Node) (edge : scope.Occurrence)
    (id : graph.Instance) (a : graph.Algorithm) : scope.Task :=
  if edge.in_open then .Enter ⟨id,p.owner,.Inline n,a.parameters⟩
  else .Enter ⟨id,edge.owner,.Block n,a.parameters⟩

def continues (g : graph.Graph) (p : prelude.Prelude) (n : graph.Node)
    (edge : scope.Occurrence) : graph.Term → Option scope.Task
  | .Block i => g.bodies.val[i.val]?.map (below p n edge i)
  | _ => some (.Children n edge 0#usize)

end RustM4.Ownership
