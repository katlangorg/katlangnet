import Proofs.M4.SourceCopyPrefixes
import Proofs.M4.SourceRenewedAddresses
import Proofs.M4.SourceCopyAccess

/-! A pending directive can keep its old node on renewal. When its
address lies below the old node count, the remapping has necessarily
kept that address. Its form and every original child position are
then still available, even if a body was edited. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy CopyWalk

theorem Remapped.old_directive {a b : Analysis} {c : Copies} {roots : Vec graph.Instance}
    (mapped : Remapped a b c)
    (make : Copies.of a.program (alloc.vec.Vec.deref a.deferred.text)
      (alloc.vec.Vec.deref roots) = .ok (c,b.program))
    {x : modules.source.PendingBody} (pending : x ∈ b.modules.deferred.val)
    (old : x.directive.val < a.program.nodes.val.length) :
    (∃ p ∈ a.modules.deferred.val, p.directive = x.directive ∧
      Copies.body c p.body = .ok x.body) ∧
    ∀ e es, a.program.nodes.val[x.directive.val]? = some e →
      Ownership.children a.program e.term = some es →
      b.program.nodes.val[x.directive.val]? = some e ∧
        Ownership.children b.program e.term = some es := by
  obtain ⟨body,node,eachBody,eachNode,_,pendingMap⟩ := mapped.rows
  obtain ⟨nodes,members,rows,links⟩ := source_copy_prefixes make
  constructor
  · rw [pendingMap,List.mem_map] at pending
    obtain ⟨p,mem,rfl⟩ := pending
    refine ⟨p,mem,?_,eachBody p.body⟩
    change (node p.directive).val < a.program.nodes.val.length at old
    have images := (source_copy_images make).2.2.2
    exact (images _ _ (eachNode p.directive)).elim Eq.symm
      (fun h => absurd old (Nat.not_lt.mpr h.1))
  intro e es read children
  have keep : Retained {a.program with bodies := b.program.bodies} b.program :=
    ⟨List.prefix_rfl,rows,links,members,nodes⟩
  refine ⟨at_old nodes read,keep.children ?_⟩
  have eq (t : graph.Term) :
      Ownership.children {a.program with bodies := b.program.bodies} t =
        Ownership.children a.program t := by cases t <;> rfl
  rwa [eq]

end RustM4.Clauses
