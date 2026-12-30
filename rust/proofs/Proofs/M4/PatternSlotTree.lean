import Proofs.M4.PatternClaimFrame

/-! The expression builder edits other arenas. Its grouping and
list extension operations cannot overwrite a nested pattern. -/

namespace RustM4.ParserRoom.PatternSlots.Claims

open Aeneas.Std katlang_kernel RustM3 parser

open Access.Root
variable {a b : raw.Tree}

theorem bundle {i} (call : raw.Tree.bundle a = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.bundle] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Update.same rfl rfl

theorem body {out block i} (call : raw.Tree.body a out block = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨_,mid⟩,make,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact (bundle make).trans (.same rfl rfl)

theorem put {i n} (call : raw.Tree.put a i n = .ok b) : Fixed a b := by
  rw [raw.Tree.put] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
  cases opt
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Update.same rfl rfl

theorem chain {i} (call : raw.Tree.chain a = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.chain] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Update.same rfl rfl

theorem link {i op n} (call : raw.Tree.link a i op n = .ok b) : Fixed a b := by
  rw [raw.Tree.link] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
  cases opt
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Update.same rfl rfl

theorem push_expr {x i} (call : raw.Tree.push_expr a x = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Update.same rfl rfl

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
    refine Update.trans ?_ (ih mid j b run)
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

end RustM4.ParserRoom.PatternSlots.Claims

namespace RustM4.ParserRoom.PatternSlots

open Aeneas.Std katlang_kernel

variable {a b : raw.Tree}

theorem bundle {i} (call : raw.Tree.bundle a = .ok (i,b)) : Keeps a b :=
  (Claims.bundle call).toKeeps

theorem body {out block i} (call : raw.Tree.body a out block = .ok (i,b)) : Keeps a b :=
  (Claims.body call).toKeeps

theorem put {i n} (call : raw.Tree.put a i n = .ok b) : Keeps a b :=
  (Claims.put call).toKeeps

theorem chain {i} (call : raw.Tree.chain a = .ok (i,b)) : Keeps a b :=
  (Claims.chain call).toKeeps

theorem link {i op n} (call : raw.Tree.link a i op n = .ok b) : Keeps a b :=
  (Claims.link call).toKeeps

theorem push_expr {x i} (call : raw.Tree.push_expr a x = .ok (i,b)) : Keeps a b :=
  (Claims.push_expr call).toKeeps

theorem emit {f pos n i} (call : raw.Tree.emit a f pos n = .ok (i,b)) : Keeps a b :=
  (Claims.emit call).toKeeps

theorem extend {dst src} (call : raw.Tree.extend a dst src = .ok b) : Keeps a b :=
  (Claims.extend call).toKeeps

theorem group {id span n} (call : raw.Tree.group a id span = .ok (n,b)) : Keeps a b :=
  (Claims.group call).toKeeps

end RustM4.ParserRoom.PatternSlots
