import Relations.M4.Ancestry

namespace RustM4.Access

open Aeneas.Std katlang_kernel

abbrev Requirement := exposure.Requirement

def prior : List U16 → List U16 → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | a::xs, b::ys => if a = b then prior xs ys else a < b

def namesBefore (g : graph.Graph) (a b : graph.Name) : Bool :=
  match g.names.words.val[a.val]?, g.names.words.val[b.val]? with
  | some (.Text x), some (.Text y) => prior x.val y.val
  | _, _ => a < b

def earlier (g : graph.Graph) (a b : Requirement) : Bool :=
  if a.name = b.name then a.depth < b.depth else namesBefore g a.name b.name

inductive Interleave (g : graph.Graph) :
    List Requirement → List Requirement → List Requirement → Prop where
  | empty : Interleave g [] [] []
  | leftOnly {x xs zs} : Interleave g xs [] zs → Interleave g (x::xs) [] (x::zs)
  | rightOnly {y ys zs} : Interleave g [] ys zs → Interleave g [] (y::ys) (y::zs)
  | left {x xs y ys zs} : earlier g y x = false → Interleave g xs (y::ys) zs →
      Interleave g (x::xs) (y::ys) (x::zs)
  | right {x xs y ys zs} : earlier g y x = true → Interleave g (x::xs) ys zs →
      Interleave g (x::xs) (y::ys) (y::zs)

end RustM4.Access
