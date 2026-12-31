import Proofs.M4.SourceScheduleHead
import Proofs.M4.SourceScheduleMarkers

/-! A rewritten parameter at the head of a path is recognized directly.
Only other heads and dotted rows can require a written reference. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Structural «structure»

def RuntimeRow (g : graph.Graph) (f : Facts) (n : graph.Node) : Prop :=
  ∃ q d m, Layout g q d ∧ preflight.Part.Expr n ∈ d.nodes ∧ Below d (.Expr n) m ∧
    (∀ j e, queries.path_head g n = .ok j → graph.Graph.expr g j = .ok e →
      (∀ k, e.term ≠ .Parameter k) → j.val < f.references.val.length) ∧
    (∀ e, graph.Graph.expr g n = .ok e →
      ∀ a b c u v, e.term = .Dot a b c u v → n.val < f.references.val.length)

variable {g : graph.Graph} {f : Facts} {n : graph.Node}

private theorem parameter_read {e} (get : graph.Graph.expr g n = .ok e)
    (bound : (∀ k, e.term ≠ .Parameter k) → n.val < f.references.val.length) :
    ∃ b, queries.Facts.parameter f g n = .ok b := by
  rw [queries.Facts.parameter,get,bind_ok]
  by_cases direct : ∃ k, e.term = .Parameter k
  · obtain ⟨k,term⟩ := direct
    simp only [term,bind_ok,ite_true]
    exact ⟨true,rfl⟩
  have room := bound fun k h => direct ⟨k,h⟩
  have call := Roles.reference (f := f) (n := n) (List.getElem?_eq_getElem room)
  generalize f.references.val[n.val]'room = r at call
  cases e.term <;> simp only [bind_ok,Bool.false_eq_true,↓reduceIte,call] <;>
    cases r.resolution <;> exact ⟨_,rfl⟩

private theorem route_read (r : Reference) (waiting named : Bool) (x y : graph.Name) :
    ∃ b, (match r.route with
      | .Pending => if waiting then if x = y then Result.ok true else .ok named else .ok false
      | .Declared _ | .BranchOnly _ | .Failure => .ok false
      | .Intrinsic m _ => match m with
        | .May => if x = y then .ok true else .ok named
        | .Always => .ok (x = y)
      | .Extension m => match m with
        | .May => if x = y then .ok true else .ok named
        | .Always => .ok false) = .ok b := by
  cases r.route <;> try exact ⟨_,rfl⟩
  case Intrinsic m _ => cases m <;> first | exact ⟨_,rfl⟩ | split_ifs <;> exact ⟨_,rfl⟩
  case Extension m => cases m <;> first | exact ⟨_,rfl⟩ | split_ifs <;> exact ⟨_,rfl⟩
  split_ifs <;> exact ⟨_,rfl⟩

theorem runtime_read (ok : RuntimeRow g f n) (waiting : Bool) :
    ∃ b, queries.Facts.runtime_row f g n waiting = .ok b := by
  obtain ⟨q,d,m,lay,here,dep,heads,dots⟩ := ok
  obtain ⟨j,e,head,get,_⟩ := path_head lay here dep
  obtain ⟨param,check⟩ := parameter_read get (heads _ _ head get)
  rw [queries.Facts.runtime_row,head,bind_ok,check,bind_ok]
  cases param
  case true => exact ⟨true,rfl⟩
  obtain ⟨u,read,_,_⟩ := spine_edges lay here
  simp only [Bool.false_eq_true,↓reduceIte,read,bind_ok]
  cases eq : u.term <;> try exact ⟨_,rfl⟩
  have room := dots u read _ _ _ _ _ eq
  have call := Roles.reference (f := f) (n := n) (List.getElem?_eq_getElem room)
  simp only [get,bind_ok]
  cases e.term <;> simp only [bind_ok,call] <;> apply route_read

end RustM4.Configured.Schedule
