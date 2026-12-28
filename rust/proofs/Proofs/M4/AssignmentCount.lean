import Proofs.M4.SlotCount
import Proofs.M4.RootReturns

/-! An unpacking signature adds no body. Each written target adds a
helper and a projection. None of the writes can shrink the body table. -/

namespace RustM4.Lowering.SlotCount

open Aeneas.Std katlang_kernel Access.Root

private theorem capture_list (r : lower.Region) (text : Slice U16) :
    ∀ it (g : graph.Graph) ps, Returns (fun p : graph.Graph × alloc.vec.Vec graph.Pattern => p.1.bodies = g.bodies)
      (lower.Region.unpack_loop it r text g ps) := by
  apply lower.Region.unpack_loop.fixpoint_induct r text
    (motive := fun loop => ∀ it (g : graph.Graph) ps, Returns (fun p : graph.Graph × alloc.vec.Vec graph.Pattern => p.1.bodies = g.bodies) (loop it g ps))
  · frame_admissible
  · intro loop ih it g ps out run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some p =>
      cases p <;> try solve | simp at run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      have same := ih _ _ _ out run
      exact same

private theorem unpack {r : lower.Region} {text : Slice U16} {xs g i u}
    (call : r.unpack xs text g = .ok (i,u)) : u.bodies = g.bodies := by
  unfold lower.Region.unpack at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,inner,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (signature call).trans ((signature inner).trans (capture_list r text _ _ _ _ read))

private theorem targets (r : lower.Region) (owner : graph.Instance) (src : graph.Property)
    (text : Slice U16) (sig : graph.Patterns) :
    ∀ it (g : graph.Graph), Returns (fun z : graph.Graph => g.bodies.val.length ≤ z.bodies.val.length)
      (lower.Region.assignment_loop it r owner src text g sig) := by
  apply lower.Region.assignment_loop.fixpoint_induct r owner src text sig
    (motive := fun loop => ∀ it (g : graph.Graph),
      Returns (fun z : graph.Graph => g.bodies.val.length ≤ z.bodies.val.length) (loop it g))
  · frame_admissible
  · intro loop ih it g out run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact Nat.le_refl _
    | some t =>
      obtain ⟨i,p⟩ := t
      cases p <;> try solve | simp at run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,helper,run⟩ := returned run
      obtain ⟨⟨_,_⟩,value,run⟩ := returned run
      obtain ⟨⟨_,_⟩,bundle,run⟩ := returned run
      obtain ⟨⟨_,_⟩,editHelper,run⟩ := returned run
      obtain ⟨⟨_,_⟩,projection,run⟩ := returned run
      obtain ⟨⟨_,_⟩,callee,run⟩ := returned run
      obtain ⟨⟨_,_⟩,arg,run⟩ := returned run
      obtain ⟨⟨_,_⟩,args,run⟩ := returned run
      obtain ⟨⟨_,_⟩,invoke,run⟩ := returned run
      obtain ⟨⟨_,_⟩,rows,run⟩ := returned run
      obtain ⟨⟨_,_⟩,editWrapper,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,stored,run⟩ := returned run
      have size := ih _ _ _ run
      rw [declaration stored,update_count editWrapper,single rows,scalar invoke,single args,
        scalar arg,scalar callee,(SlotCount.slot projection).2,update_count editHelper,single bundle,
        scalar value,(SlotCount.slot helper).2] at size
      exact Nat.le_trans (Nat.le_add_right _ 2) size

theorem assignment {r : lower.Region} {owner src xs text g u}
    (call : r.assignment owner src xs text g = .ok u) :
    g.bodies.val.length ≤ u.bodies.val.length := by
  unfold lower.Region.assignment at call
  obtain ⟨⟨_,_⟩,build,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  have size := targets r owner src text _ _ _ _ call
  rwa [unpack build] at size

end RustM4.Lowering.SlotCount
