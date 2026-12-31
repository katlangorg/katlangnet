import Proofs.M4.SourceRecorded
import Proofs.M4.SourceCopyIndexes

/-! A selected arm is copied with its directive. Both lookups use
the indexes returned with the new graph, including when a shared
handle is absent. Recording a copied expression costs at most one
entry in each of the two origin tables. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source materialization.copy

variable {a : Analysis} {c : Copies} {g : graph.Graph} {o : Origins}

theorem recorded_new (fresh : Origins.new = .ok o) :
    Recorded o ∧ o.sources.entries.val = [] ∧ o.latest.entries.val = [] := by
  obtain ⟨_,empty,ok,small,_⟩ := Ownership.empty graph.Node
  rw [Origins.new,empty,bind_ok] at fresh
  cases Result.ok_injective fresh
  exact ⟨⟨ok,ok⟩,small,small⟩

theorem copy_ready {rs : Slice graph.Instance}
    (call : Copies.of a.program (alloc.vec.Vec.deref a.deferred.text) rs = .ok (c,g))
    (room : RoomFor a.deferred.origins c.pairs.val.length) : CopyReady a rs := by
  obtain ⟨bodies,nodes⟩ := source_copy_indexes call
  exact ⟨c,g,call,bodies,nodes,room⟩

def one_root (i : graph.Instance) := Array.to_slice (Array.make 1#usize [i])

theorem copy_item {item : PendingBody} (prior : Recorded a.deferred.origins)
    (call : Copies.of a.program (alloc.vec.Vec.deref a.deferred.text)
      (one_root item.body) = .ok (c,g))
    (room : RoomFor a.deferred.origins c.pairs.val.length) :
    ∃ out b, materialization.copied a item = .ok (out,b) ∧ b.program = g ∧
      Copies.body c item.body = .ok out.body ∧ Copies.node c item.directive = .ok out.directive ∧
      Recorded b.deferred.origins ∧
      b.deferred.origins.sources.entries.val.length ≤
        a.deferred.origins.sources.entries.val.length + c.pairs.val.length ∧
      b.deferred.origins.latest.entries.val.length ≤
        a.deferred.origins.latest.entries.val.length + c.pairs.val.length := by
  obtain ⟨bodies,nodes⟩ := source_copy_indexes call
  obtain ⟨_,_,_,_,_,_,first,second,_⟩ :=
    source_clause_remap bodies nodes a.modules.sources a.modules.deferred
  obtain ⟨z,record,ok,left,right⟩ := prior.extend c room
  unfold one_root at call
  simp only [materialization.copied,lift,bind_ok,call,uncurry_apply_pair,record,first,second]
  exact ⟨_,_,rfl,rfl,rfl,rfl,ok,left,right⟩

end RustM4.Clauses
