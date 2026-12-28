import Relations.M4.Demand

/-! Output spreading is a property of the chosen binding at a call
site. Written arguments, including an explicitly empty list, form a
call. An argumentless dot is a call here only on a certain extension
miss. A read and a callback do not spread. -/

namespace RustM4.Spread

open Aeneas.Std katlang_kernel

def invoked (term : graph.Term) (route : «structure».Route) : Bool :=
  match term with
  | .Call _ _ | .Dot _ _ _ (some _) _ => true
  | .Dot _ _ _ none _ =>
    match route with
    | .Extension .Always => true
    | _ => false
  | _ => false

def admits : walk.Position → Bool
  | .Output _ | .Assignment | .Argument _ | .Selector | .Item | .Expanded => true
  | _ => false

def written (p : overlay.Place) : Option graph.Node :=
  match p.origin with
  | .Written n => some n
  | _ => none

def fresh (n : graph.Node) (o : overlay.Origin) : overlay.Place :=
  ⟨o,n,n,.Pending,false,none⟩

structure Extension (g h : graph.Graph) (m u : overlay.Map)
    (n : graph.Node) (e : graph.Expression) (o : overlay.Origin) : Prop where
  address : n.val = g.nodes.val.length
  paired : n.val = m.places.val.length
  expression : h.nodes.val = g.nodes.val ++ [e]
  origin : u.places.val = m.places.val ++ [fresh n o]
  unchanged : {h with nodes := g.nodes} = g
  names : u.named = m.named

end RustM4.Spread
