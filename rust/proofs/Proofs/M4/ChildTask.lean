import Proofs.M4.ChildOrder
import Proofs.M4.Schedule

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {n : graph.Node} {w : Work} {ts : List scope.Task}
variable {e : graph.Expression} {xs : List Address}

def descend (parent : graph.Node) (r : scope.Occurrence) (p : walk.Position) :=
  {r with parent := some parent, position := p}

def later (n : graph.Node) (r : scope.Occurrence) (i : Usize) (ts : List scope.Task) :
    Option Child → List scope.Task
  | none => ts
  | some (x,p) => .Visit x (descend n r p) :: .Children n r (RustM3.Layout.inc i) :: ts

theorem child_step (s : scope.Scopes) (p : prelude.Prelude)
    (read : g.nodes.val[n.val]? = some e) (ordered : children g e.term = some xs)
    (stack : Stack w ts) (r : scope.Occurrence) (i : Usize)
    (space : xs.length ≤ Usize.max) (room : ts.length + 2 ≤ Usize.max) :
    ∃ z, ∃ child : Option Child, scope.Builder.step ⟨s,w,p⟩ g (.Children n r i) = .ok ⟨s,z,p⟩ ∧
      child.map address = xs[i.val]? ∧ Stack z (later n r i ts child) ∧
      (child ≠ none → (RustM3.Layout.inc i).val = i.val+1) := by
  obtain ⟨o,call,eq⟩ := child_order ordered i
  have item := (Admit.expr_iff g _ _).mpr read
  cases o with
  | none => exact ⟨w,none,by simp [scope.Builder.step,item,call],eq,stack,by simp⟩
  | some a =>
    obtain ⟨x,position⟩ := a
    have readAt : xs[i.val]? = some (address (x,position)) := eq.symm
    have within := (List.getElem?_eq_some_iff.mp readAt).choose
    obtain ⟨u,push,first⟩ := stack.push (.Children n r (RustM3.Layout.inc i)) (by omega)
    obtain ⟨v,put,all⟩ := first.push (.Visit x (descend n r position)) (by simp;omega)
    refine ⟨v,some (x,position),?_,eq,all,fun _ => RustM3.Layout.inc_val i (within.trans_le space)⟩
    unfold RustM3.Layout.inc at push
    unfold descend at put
    simp [scope.Builder.step,item,call,lift,push,scope.Occurrence.child,put]

end RustM4.Ownership
