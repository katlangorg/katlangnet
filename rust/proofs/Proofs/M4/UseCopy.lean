import Proofs.M4.UsePut

/-! Copying call arguments can only add ordinary nodes to the new
argument list. The source remains readable after each append. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

open RustM2

theorem Space.item {idx} (ok : z.bundle out) (get : raw.Tree.item z.tree out idx = .ok (some n)) :
    z.node n := by
  obtain ⟨_,list,read,valid⟩ := ok
  simp only [raw.Tree.item,fetch,deref_val,bind_ok] at get
  rw [read] at get
  dsimp only at get
  cases h : list.val[idx.val]? with
  | none => rw [h] at get; cases Result.ok_injective get
  | some _ =>
    rw [h] at get
    cases Result.ok_injective get
    exact valid _ (List.mem_of_getElem? h)

open Access.Root

private theorem copy_loop (dst src count) :
    ∀ a i, Returns (fun b => Safe ⟨a,xs,u⟩ → Space.bundle ⟨a,xs,u⟩ dst →
      Space.bundle ⟨a,xs,u⟩ src → Progress ⟨a,xs,u⟩ ⟨b,xs,u⟩)
        (raw.Tree.extend_loop a dst src count i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src count
    (motive := fun loop => ∀ a i, Returns (fun b => Safe ⟨a,xs,u⟩ →
      Space.bundle ⟨a,xs,u⟩ dst → Space.bundle ⟨a,xs,u⟩ src →
      Progress ⟨a,xs,u⟩ ⟨b,xs,u⟩) (loop a i))
  · frame_admissible
  intro loop ih tree i last run before target sourceRow
  dsimp only at run
  split at run
  · obtain ⟨o,read,run⟩ := returned run
    obtain ⟨mid,step,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    have adding : Progress ⟨tree,xs,u⟩ ⟨mid,xs,u⟩ := by
      cases o
      · cases Result.ok_injective step;exact before.same
      exact before.add step target.1 (Space.item sourceRow read)
    exact adding.trans (ih mid j last run adding.safe (adding.bundle target)
      (adding.bundle sourceRow))
  cases Result.ok_injective run
  exact before.same

theorem Safe.copy {dst src} (ok : Safe ⟨a,xs,u⟩)
    (call : raw.Tree.extend a dst src = .ok b) (target : Space.bundle ⟨a,xs,u⟩ dst)
    (sourceRow : Space.bundle ⟨a,xs,u⟩ src) : Progress ⟨a,xs,u⟩ ⟨b,xs,u⟩ := by
  rw [raw.Tree.extend] at call
  obtain ⟨_,_,call⟩ := returned call
  exact copy_loop _ _ _ a _ b call ok target sourceRow

end RustM4.ParserRoom.Uses
