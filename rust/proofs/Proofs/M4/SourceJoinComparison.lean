import Proofs.M4.SourceJoinView
import Proofs.M4.SourceJoinTracker

/-! The submitted copy retains its complete postorder, even when
the surviving names remove every entry of its preorder. The exact
postorder pass supplies the comparison classes for both views. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

abbrev empty_access := Array.to_slice (Aeneas.Std.Array.empty host.Access)

def Tracked (g : graph.Graph) (start : admission.declarations.Tracker)
    (order : admission.order.Order) : Prop :=
  ∃ (filled : admission.declarations.Tracker) (seen os : List Written.Occurrence),
    admission.declarations.Tracker.add_loop0
      ⟨alloc.vec.Vec.deref order.after,0⟩ start g empty_access = .ok filled ∧
    Ownership.Aligned filled.exact.table ∧
    List.Forall₂ (Written.Stored g filled.exact) order.before.val os ∧
    (∀ b ∈ seen, Written.Stored g filled.exact b.id b) ∧
    Ownership.Aligned start.first ∧ Written.First seen start.first ∧
    start.first.entries.val.length + order.before.val.length ≤ Usize.max

variable {ready g : graph.Graph} {xs : List graph.Instance}
  {joined : scope.Index Unit} {order : admission.order.Order}
  {start : admission.declarations.Tracker}

def JoinedOrder (ready g : graph.Graph) (xs : List graph.Instance)
    (order : admission.order.Order) (start : admission.declarations.Tracker) :=
  ∀ v : alloc.vec.Vec graph.Instance, v.val = kept ready xs g order →
    Tracked g start {order with before := v}

theorem compare_kept (found : Surviving ready xs joined)
    (readable : ∀ i ∈ order.before.val, ∃ b, g.bodies.val[i.val]? = some b)
    (prepared : JoinedOrder ready g xs order start) :
    ∃ ys result out,
      admission.joining.check_copy_loop ⟨alloc.vec.Vec.deref order.before,0⟩
        g.levels g.next_identity g.names g.nodes g.rows g.links g.patterns
        g.bodies g.members joined (alloc.vec.Vec.new graph.Instance) = .ok ys ∧
      ys.val = kept ready xs g order ∧
      admission.declarations.Tracker.add start g empty_access {order with before := ys} =
        .ok (result,out) ∧
      ∀ c, result = some c → c.next ∈ order.before.val := by
  obtain ⟨ys,run,eq⟩ := filtered_copy found readable
  obtain ⟨filled,seen,os,pass,ok,packed,prior,valid,first,room⟩ := prepared ys eq
  obtain ⟨out,compare,_,_,_,next⟩ := source_join_tracker
    (order := {order with before := ys}) pass ok packed prior valid first room
  refine ⟨ys,Written.selected (Written.differences seen os),out,run,eq,compare,?_⟩
  intro c matchAt
  have inside : c.next ∈ ys.val := next c matchAt
  rw [eq] at inside
  exact (List.mem_filter.mp inside).1

end RustM4.Clauses
