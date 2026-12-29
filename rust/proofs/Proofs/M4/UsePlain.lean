import Proofs.M4.UsePublish

/-! Patterns, classification edits and declarations with no direct
body preserve all ordinary addresses, including in suspended work. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

def Quiet (a b : raw.Tree) := ∀ xs, Safe ⟨a,xs,[]⟩ → Progress ⟨a,xs,[]⟩ ⟨b,xs,[]⟩

theorem Quiet.refl (a) : Quiet a a := fun _ h => h.same

theorem Quiet.trans (first : Quiet a b) (last : Quiet b c) : Quiet a c := fun xs ok =>
  (first xs ok).trans (last xs (first xs ok).safe)

theorem Quiet.same (bodies : b.bodies = a.bodies) (groups : b.groups = a.groups)
    (nodes : b.nodes = a.nodes) (bundles : b.bundles = a.bundles) (links : b.links = a.links) :
    Quiet a b :=
  fun _ ok => ok.simple (Extension.fixed_tables bodies groups bundles
    (by rw [nodes];intros;assumption)) nodes links bodies

theorem Quiet.no_body (step : Addition a b []) (nodes : b.nodes = a.nodes)
    (links : b.links = a.links) : Quiet a b :=
  fun xs ok => ok.publish step nodes links ((step.stable xs).sound ok.sound) (by simp)

theorem unheaded {id d} (call : raw.Tree.declare a id d = .ok b) (empty : prop d = []) :
    Quiet a b := by
  have step := Blocks.declare call
  rw [empty] at step
  exact Quiet.no_body step (declaration call).1 (declaration call).2

theorem classified {id g back}
    (call : declarations.groups.Tree.clauses_mut a id = .ok (g,back)) :
    Quiet a (back {g with grouping := .Ordinary}) := by
  obtain ⟨nodes,links⟩ := mutation call {g with grouping := .Ordinary}
  exact Quiet.no_body (edit (z := {g with grouping := .Ordinary}) call
    (List.append_nil _).symm) nodes links

end RustM4.ParserRoom.Uses
