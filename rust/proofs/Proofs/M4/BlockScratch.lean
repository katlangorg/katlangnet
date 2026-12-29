import Proofs.M4.BlockNodes
import Proofs.M4.BlockAppend

/-! Call and recovery code can build a temporary bundle by appending
one node and copying existing rows. It cannot change a caller's rows.
The same reasoning covers lists of open targets. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

open Access.Root

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

structure Writes (a b : raw.Tree) (k : Nat) : Prop where
  bodies : b.bodies = a.bodies
  nodes : b.nodes = a.nodes
  claims : claimed b = claimed a
  size : a.bundles.val.length ≤ b.bundles.val.length
  other : ∀ i, k ≠ i → b.bundles.val[i]? = a.bundles.val[i]?

theorem Writes.refl (a i) : Writes a a i := ⟨rfl,rfl,rfl,le_rfl,fun _ _ => rfl⟩

theorem Writes.trans (ab : Writes a b i) (bc : Writes b c i) : Writes a c i :=
  ⟨bc.bodies.trans ab.bodies,bc.nodes.trans ab.nodes,bc.claims.trans ab.claims,
   ab.size.trans bc.size,fun j ne => (bc.other j ne).trans (ab.other j ne)⟩

theorem Put.writes (step : Put a b i n) : Writes a b i := by
  exact ⟨step.unaltered,step.nodes_eq,step.claims,step.bundles,step.other⟩

theorem Writes.opened (step : Writes a b i) (target : ∃ s ∈ a.bodies.val, s.opens.val = i) :
    Stable a b := by
  intro xs
  apply Growth.preserved (Growth.same step.bodies step.size (by rw [step.nodes];intros;assumption))
  · rw [step.claims]
  obtain ⟨s,m,rfl⟩ := target
  exact fun ok j h => step.other j fun eq => (ok.opens _ m).2 (eq.symm ▸ h)

theorem temporary (make : raw.Tree.bundle a = .ok (out,b))
    (change : Writes b c out.val) : Extension a c := by
  obtain ⟨grow,fresh,_,_⟩ := bundle make
  refine ⟨?_,change.claims.trans grow.fixed,?_⟩
  · have eq : b.bodies = a.bodies := by
      rw [raw.Tree.bundle] at make
      obtain ⟨_,_,make⟩ := returned make
      cases Result.ok_injective make
      rfl
    apply Growth.same (change.bodies.trans eq) (grow.bundles.trans change.size)
    rw [change.nodes]
    exact grow.nodes
  intro k low
  exact (change.other k (by omega)).trans (grow.previous k low)

private theorem extended (dst : raw.Bundle) (src n) :
    ∀ a i, Returns (fun b => Writes a b dst.val) (raw.Tree.extend_loop a dst src n i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Returns (fun b => Writes a b dst.val) (loop a i))
  · frame_admissible
  intro loop ih a i b run
  dsimp only at run
  split at run
  · obtain ⟨o,_,run⟩ := returned run
    obtain ⟨mid,step,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    refine Writes.trans ?_ (ih mid j b run)
    cases o with
    | none => cases Result.ok_injective step;exact .refl _ _
    | some => exact (put step).writes
  cases Result.ok_injective run
  exact .refl _ _

theorem extend {dst src} (call : raw.Tree.extend a dst src = .ok b) :
    Writes a b dst.val := by
  rw [raw.Tree.extend] at call
  obtain ⟨_,_,call⟩ := returned call
  exact extended _ _ _ a _ b call

end RustM4.ParserRoom.Blocks
