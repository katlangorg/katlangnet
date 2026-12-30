import Proofs.M4.ListedMembers
import Proofs.M4.SlotCount

/-! Assignment lowering preserves every existing kind and arm vector.
Only the written helper and inferred projection allocate bodies. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourceAssignmentBranches

open Access.Root Lowering.SlotCount

private def Kept (g h : graph.Graph) : Prop :=
  ∀ (j : graph.Instance) a, g.bodies.val[j.val]? = some a →
    ∃ b, h.bodies.val[j.val]? = some b ∧ b.kind = a.kind ∧ b.arms = a.arms

private def Step (g h : graph.Graph) : Prop :=
  Kept g h ∧ ∀ (j : graph.Instance) a, g.bodies.val.length ≤ j.val →
    h.bodies.val[j.val]? = some a → a.kind ≠ .Family

variable {g h v : graph.Graph} {i : graph.Instance}

private theorem Step.trans (first : Step g h) (second : Step h v) : Step g v := by
  constructor
  · intro j a read
    obtain ⟨b,seen,kind,arms⟩ := first.1 j a read
    obtain ⟨c,found,kind',arms'⟩ := second.1 j b seen
    exact ⟨c,found,kind'.trans kind,arms'.trans arms⟩
  intro j a fresh read
  by_cases inside : j.val < h.bodies.val.length
  · have mid : h.bodies.val[j.val]? = some h.bodies.val[j.val] := List.getElem?_eq_getElem inside
    obtain ⟨b,seen,kind,_⟩ := second.1 j _ mid
    rw [Option.some.inj (read.symm.trans seen),kind]
    exact first.2 j _ fresh mid
  exact second.2 j a (Nat.le_of_not_gt inside) read

private theorem Step.fixed (size : h.bodies.val.length = g.bodies.val.length)
    (old : Kept g h) : Step g h := by
  refine ⟨old,?_⟩
  intro j a fresh read
  rw [← size] at fresh
  rw [List.getElem?_eq_none fresh] at read
  contradiction

private theorem Step.same (eq : h.bodies = g.bodies) : Step g h := by
  apply Step.fixed (by rw [eq])
  intro j a read
  exact ⟨a,by rwa [eq],rfl,rfl⟩

private theorem Step.scalar {n x p} (s : Step g h)
    (call : graph.Graph.expression h x p = .ok (n,v)) : Step g v :=
  s.trans (.same (Lowering.SlotCount.scalar call))

private theorem Step.single {n x} (s : Step g h)
    (call : graph.Graph.single h x = .ok (n,v)) : Step g v :=
  s.trans (.same (Lowering.SlotCount.single call))

private theorem Step.slot {k} (call : graph.Graph.slot g k = .ok (i,h))
    (other : k ≠ .Family) : Step g h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨table,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have added : table.val = g.bodies.val ++ [Lowering.unused g.next_identity k] :=
    Host.pushedAny push
  constructor
  · intro j a read
    refine ⟨a,?_,rfl,rfl⟩
    change table.val[j.val]? = some a
    rwa [added,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  intro j a fresh read
  change table.val[j.val]? = some a at read
  rw [added,List.getElem?_append_right fresh] at read
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? read)
  exact other

-- The edited slot can be the owner of the newly published property.
private theorem Step.edit {a back} (call : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm) (kind : b.kind = a.kind) (arms : b.arms = a.arms) :
    Step g (back b) := by
  obtain ⟨found,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  apply Step.fixed (Lowering.put_length g i b)
  intro j x read
  by_cases same : j = i
  · subst j
    cases Option.some.inj (read.symm.trans found)
    exact ⟨b,Lowering.put_self found b,kind,arms⟩
  exact ⟨x,(Lowering.put_other g same b).trans read,rfl,rfl⟩

private theorem Step.declare {p m} (call : graph.Graph.declare g p = .ok (m,h)) :
    Step g h := by
  unfold graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨properties,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact Step.edit edit {a with properties} rfl rfl

-- The capture loop updates only names. The two signatures go into the
-- pattern table, including the synthetic unpack pattern for an empty list.
private theorem captures (r : lower.Region) (text : Slice U16) :
    ∀ it (g : graph.Graph) ps, Returns
      (fun p : graph.Graph × alloc.vec.Vec graph.Pattern => p.1.bodies = g.bodies)
      (lower.Region.unpack_loop it r text g ps) := by
  apply lower.Region.unpack_loop.fixpoint_induct r text
    (motive := fun loop => ∀ it (g : graph.Graph) ps, Returns
      (fun p : graph.Graph × alloc.vec.Vec graph.Pattern => p.1.bodies = g.bodies) (loop it g ps))
  · frame_admissible
  · intro loop ih it g ps out run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      rfl
    | some p =>
      cases p <;> try solve | simp at run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      have same := ih _ _ _ out run
      exact same

private theorem unpack {r : lower.Region} {xs text sigId}
    (call : r.unpack xs text g = .ok (sigId,h)) : Step g h := by
  unfold lower.Region.unpack at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,loop,call⟩ := returned call
  obtain ⟨⟨_,_⟩,inner,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  have kept := captures r text _ _ _ _ loop
  exact .same ((signature call).trans ((signature inner).trans kept))

set_option maxHeartbeats 680000 in
private theorem targets (r : lower.Region) (owner : graph.Instance) (src : graph.Property)
    (text : Slice U16) (sigId : graph.Patterns) :
    ∀ it g, Returns (Step g) (lower.Region.assignment_loop it r owner src text g sigId) := by
  apply lower.Region.assignment_loop.fixpoint_induct r owner src text sigId
    (motive := fun loop => ∀ it g, Returns (Step g) (loop it g))
  · frame_admissible
  · intro loop ih it g out run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact .same rfl
    | some target =>
      obtain ⟨index,p⟩ := target
      cases p <;> try solve | simp at run
      obtain ⟨⟨_,names⟩,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,helper,run⟩ := returned run
      obtain ⟨⟨_,_⟩,value,run⟩ := returned run
      obtain ⟨⟨output,_⟩,bundle,run⟩ := returned run
      obtain ⟨⟨binding,_⟩,editHelper,run⟩ := returned run
      obtain ⟨⟨_,_⟩,projection,run⟩ := returned run
      obtain ⟨⟨_,_⟩,callee,run⟩ := returned run
      obtain ⟨⟨_,_⟩,arg,run⟩ := returned run
      obtain ⟨⟨_,_⟩,args,run⟩ := returned run
      obtain ⟨⟨_,_⟩,invoke,run⟩ := returned run
      obtain ⟨⟨rows,_⟩,singleton,run⟩ := returned run
      obtain ⟨⟨wrapper,_⟩,editWrapper,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,publish,run⟩ := returned run
      have named : Step g {g with names} := .same rfl
      have first := named.trans (Step.slot helper (by simp))
      have read := (first.scalar value).single bundle
      have bound := read.trans (Step.edit editHelper {binding with
        parameters := sigId, output, assignment := some (.Helper sigId index)} rfl rfl)
      have next := bound.trans (Step.slot projection (by simp))
      have inputs := ((next.scalar callee).scalar arg).single args
      have result := (inputs.scalar invoke).single singleton
      have wrapped := result.trans (Step.edit editWrapper {wrapper with
        output := rows, assignment := some (.Projection src.body index)} rfl rfl)
      exact (wrapped.trans (Step.declare publish)).trans (ih _ _ out run)

end SourceAssignmentBranches

open SourceAssignmentBranches in
theorem source_assignment_branches {r : lower.Region} {i : graph.Instance} {p : graph.Property}
    {xs : Slice raw.Pattern} {text : Slice U16} {g h : graph.Graph}
    (call : lower.Region.assignment r i p xs text g = .ok h) :
    (∀ (j : graph.Instance) a, g.bodies.val[j.val]? = some a →
      ∃ b, h.bodies.val[j.val]? = some b ∧ b.kind = a.kind ∧ b.arms = a.arms) ∧
    (∀ (j : graph.Instance) a, g.bodies.val.length ≤ j.val →
      h.bodies.val[j.val]? = some a → a.kind ≠ .Family) := by
  unfold lower.Region.assignment at call
  obtain ⟨⟨sigId,_⟩,build,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (unpack build).trans (targets r i p text sigId _ _ h call)

end RustM4.SourceAdmission
