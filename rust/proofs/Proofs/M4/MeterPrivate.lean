import Proofs.M4.MeterPut
import Proofs.M4.MeterFresh

/-! A fresh argument bundle is outside the suspended open lists.
Copying any number of rows into it consumes no normalization reserve. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

variable {keys : List Nat}

private theorem extend_loop (dst src : raw.Bundle) (count : Usize) :
    ∀ a i, Returns (fun b => dst.val ∉ keys → Pays a keys b keys 0)
      (raw.Tree.extend_loop a dst src count i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src count
    (motive := fun loop => ∀ a i, Returns (fun b => dst.val ∉ keys → Pays a keys b keys 0)
      (loop a i))
  · frame_admissible
  intro loop ih a i b run miss
  dsimp only at run
  split at run
  · obtain ⟨o,_,run⟩ := returned run
    obtain ⟨mid,step,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    have start : Pays a keys mid keys 0 := by
      cases o
      · cases Result.ok_injective step;exact .refl _ _
      exact private_put step miss
    exact start.trans (ih mid j b run miss)
  cases Result.ok_injective run
  exact .refl _ _

theorem extend {src} (call : raw.Tree.extend a out src = .ok b) (miss : out.val ∉ keys) :
    Pays a keys b keys 0 := by
  rw [raw.Tree.extend] at call
  obtain ⟨_,_,call⟩ := returned call
  exact extend_loop _ _ _ a _ b call miss

theorem unused (call : raw.Tree.bundle a = .ok (out,b)) (ok : Valid a keys) : out.val ∉ keys :=
  fun mem => Nat.not_lt_of_ge (Blocks.bundle call).2.1.ge (ok.guarded.2.1 _ mem)

theorem single (call : raw.Tree.bundle a = .ok (out,b)) (add : raw.Tree.put b out n = .ok c) :
    Spent a c 1 := by
  intro keys ok
  exact ((bundle call keys).trans (private_put add (unused call ok))) ok

theorem extra {src t} (call : raw.Tree.bundle a = .ok (out,b))
    (add : raw.Tree.put b out n = .ok c) (copy : raw.Tree.extend c out src = .ok t) :
    Spent a t 1 := by
  intro keys ok
  exact ((single call add keys).trans (extend copy (unused call ok))) ok

end RustM4.ParserRoom.Meter
