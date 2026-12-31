import Proofs.M4.SourceCopyImages
import Proofs.M4.SourceRemapped
import Proofs.M4.SourceCopyEnter

/-! A selected root must be readable before the initial copy. On
renewal the root and deferred addresses either retain their old
positions or are replaced by addresses in the new part of the graph. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.source materialization.copy

structure ReadableModules (a : Analysis) : Prop where
  roots : ∀ s ∈ a.modules.sources.val, ∀ i, s.root = some i →
    i.val < a.program.bodies.val.length
  pending : ∀ x ∈ a.modules.deferred.val, x.body.val < a.program.bodies.val.length ∧
    x.directive.val < a.program.nodes.val.length

variable {a b : Analysis} {c : Copies} {roots : Vec graph.Instance}

theorem ReadableModules.schedule (prior : ReadableModules a) (chosen : SelectedRoots a roots)
    (room : a.program.bodies.val.length + a.modules.sources.val.length ≤ Usize.max) :
    ∃ c d h js, Copies.new = .ok c ∧
      Copies.of_loop0 ⟨alloc.vec.Vec.deref roots,0⟩ a.program c = .ok (h,d) ∧
      Enqueued a.program c h d [] js ∧ js.Sublist roots.val ∧ js.Nodup ∧
      ∀ i ∈ roots.val, ∃ j, Ownership.Entry d.bodies i 0#usize j := by
  have start := copy_roots (g := a.program) (roots := alloc.vec.Vec.deref roots)
  rw [deref_val] at start
  apply start
  · intro i mem
    obtain ⟨s,inTable,_,get,_⟩ := (chosen.listed i).mp mem
    exact ⟨_,List.getElem?_eq_getElem (prior.roots s inTable i get)⟩
  exact le_trans (Nat.add_le_add_left chosen.bound _) room

theorem Remapped.readable (mapped : Remapped a b c) (prior : ReadableModules a)
    (make : Copies.of a.program (alloc.vec.Vec.deref a.deferred.text)
      (alloc.vec.Vec.deref roots) = .ok (c,b.program)) : ReadableModules b := by
  obtain ⟨bodies,nodes,bs,ns⟩ := source_copy_images make
  obtain ⟨body,node,eachBody,eachNode,sourceMap,pendingMap⟩ := mapped.rows
  have within (i : graph.Instance) (small : i.val < a.program.bodies.val.length) :
      (body i).val < b.program.bodies.val.length := by
    rcases bs i _ (eachBody i) with same | fresh
    · rw [same]
      exact lt_of_lt_of_le small bodies
    exact fresh.2
  constructor
  · intro s mem j root
    rw [sourceMap,List.mem_map] at mem
    obtain ⟨x,old,rfl⟩ := mem
    obtain ⟨i,get,rfl⟩ := Option.map_eq_some_iff.mp root
    exact within i (prior.roots x old i get)
  intro x mem
  rw [pendingMap,List.mem_map] at mem
  obtain ⟨p,old,rfl⟩ := mem
  obtain ⟨valid,whereAt⟩ := prior.pending p old
  refine ⟨within _ valid,?_⟩
  change (node p.directive).val < b.program.nodes.val.length
  rcases ns _ _ (eachNode p.directive) with same | fresh
  · rw [same]
    exact lt_of_lt_of_le whereAt nodes
  exact fresh.2

end RustM4.Clauses
