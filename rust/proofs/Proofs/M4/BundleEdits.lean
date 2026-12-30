import Proofs.M4.BundleTree

/-! Edits of nodes and pattern lists leave the body addresses alone.
Writing through a mutable bundle slot preserves the table length. -/

namespace RustM4.ParserRoom.Bundles

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

abbrev Fixed (a b : raw.Tree) := Write a b none

variable {a b c : raw.Tree}

theorem Write.refl (a) : Fixed a a := .idle rfl le_rfl

theorem Write.trans (h : Fixed a b) {k} (next : Write b c k) : Write a c k := by
  intro i
  have := h i
  rw [ticket_none] at this
  have := next i
  omega

theorem put {i n} (call : raw.Tree.put a i n = .ok b) : Fixed a b := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec raw.Node))
      a.bundles.slice i = .ok (a.bundles.val[i.val]?,a.bundles.slice.set_opt i) := RustM3.update _ _
  simp only [raw.Tree.put,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bundles.val[i.val]? with
  | none => simp [hit] at call
  | some items =>
    rw [hit] at call
    obtain ⟨v,_,call⟩ := returned call
    cases Result.ok_injective call
    refine Write.idle rfl ?_
    change _ ≤ (write a.bundles i v).val.length
    simp [write_val]

theorem chain {i} (call : raw.Tree.chain a = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.chain] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Write.idle rfl le_rfl

theorem link {i op n} (call : raw.Tree.link a i op n = .ok b) : Fixed a b := by
  rw [raw.Tree.link] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
  cases opt
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Write.idle rfl le_rfl

theorem push_expr {x i} (call : raw.Tree.push_expr a x = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Write.idle rfl le_rfl

theorem emit {f pos n i} (call : raw.Tree.emit a f pos n = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.emit] at call
  exact push_expr call

private theorem extended (dst src n) :
    ∀ a i, Returns (Fixed a) (raw.Tree.extend_loop a dst src n i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Returns (Fixed a) (loop a i))
  · frame_admissible
  intro loop ih a i b run
  dsimp only at run
  split at run
  · obtain ⟨o,_,run⟩ := returned run
    obtain ⟨mid,step,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    refine Write.trans ?_ (ih mid j b run)
    cases o with
    | none => cases Result.ok_injective step;exact .refl _
    | some => exact put step
  cases Result.ok_injective run
  exact .refl _

theorem extend {dst src} (call : raw.Tree.extend a dst src = .ok b) : Fixed a b := by
  rw [raw.Tree.extend] at call
  obtain ⟨_,_,call⟩ := returned call
  exact extended _ _ _ a _ b call

theorem group {id span n} (call : raw.Tree.group a id span = .ok (n,b)) : Fixed a b := by
  rw [raw.Tree.group] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emit call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emit call
  obtain ⟨o,_,call⟩ := returned call
  cases o
  · exact emit call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,spread⟩,_,call⟩ := returned call
  cases spread
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact push_expr call
  exact emit call

end RustM4.ParserRoom.Bundles
