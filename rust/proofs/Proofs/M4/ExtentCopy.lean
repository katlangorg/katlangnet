import Proofs.M4.ExtentPut
import Proofs.M4.ExtentEmpty

/-! A spread receiver gets a fresh argument list containing the
receiver followed by the tail. The original size is taken before the
loop. It bounds the number of copies even for a missing item. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open RustM2 Access.Root

theorem size {v} (call : raw.Tree.size a out = .ok v) :
    out.val < a.bundles.val.length ∧ width a out.val = v.val := by
  simp only [raw.Tree.size,fetch,deref_val,bind_ok] at call
  cases h : a.bundles.val[out.val]? with
  | none => simp [h] at call
  | some items =>
    simp [h] at call
    subst v
    exact ⟨(List.getElem?_eq_some_iff.mp h).choose,by simp [width,h]⟩

private def Copies (a : raw.Tree) (dst : raw.Bundle) (idx count : Usize) (b : raw.Tree) :=
  b.links = a.links ∧ width b dst.val ≤ width a dst.val + (count.val - idx.val)

private theorem copy_loop (dst src : raw.Bundle) (count : Usize) :
    ∀ a i, Returns (Copies a dst i count) (raw.Tree.extend_loop a dst src count i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src count
    (motive := fun loop => ∀ a i, Returns (Copies a dst i count) (loop a i))
  · frame_admissible
  intro loop ih a i b run
  dsimp only at run
  split at run
  · rename_i step
    obtain ⟨o,_,run⟩ := returned run
    obtain ⟨mid,one,run⟩ := returned run
    obtain ⟨j,inc,run⟩ := returned run
    obtain ⟨links,bound⟩ := ih mid j b run
    have low : i.val < count.val := step
    have added : j.val = i.val + 1 := by
      cases Result.ok_injective inc
      rw [Structural.saturated]
      exact Nat.min_eq_right (low.trans_le (by scalar_tac))
    cases o with
    | none =>
      cases Result.ok_injective one
      exact ⟨links,by omega⟩
    | some item =>
      rw [Meter.put_width (Blocks.put one)] at bound
      exact ⟨links.trans (put_tables one).1,by omega⟩
  cases Result.ok_injective run
  exact ⟨rfl,Nat.le_add_right ..⟩

theorem copy {src} (call : raw.Tree.extend a out src = .ok b) :
    b.links = a.links ∧ width b out.val ≤ width a out.val + width a src.val := by
  rw [raw.Tree.extend] at call
  obtain ⟨count,read,call⟩ := returned call
  rw [(size read).2]
  obtain ⟨links,cap⟩ := copy_loop out src count a _ b call
  exact ⟨links,cap.trans (Nat.add_le_add_left (Nat.sub_le ..) _)⟩

end RustM4.ParserRoom.Extent
