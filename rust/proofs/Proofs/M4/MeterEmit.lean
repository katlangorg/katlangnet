import Proofs.M4.MeterGrowth

/-! Appending a single expression preserves the depth ordering.
Copying a grouped expression uses its actual form and depth. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Blocks (Growth)

theorem push {e} (call : raw.Tree.push_expr a e = .ok (n,b))
    (safe : Ranked a → Edge a e.form e.chain.val) : Spent a b 1 := by
  obtain ⟨step,_⟩ := Blocks.push call
  intro keys valid
  refine settled ⟨?_,valid.guarded.grow step.toGrowth⟩ ?_
    (widths (fun k h => step.previous k (valid.guarded.2.1 k h)))
  · intro x mem
    rw [raw.Tree.push_expr] at call
    obtain ⟨u,put,call⟩ := returned call
    cases Result.ok_injective call
    change x ∈ u.val at mem
    rw [Host.pushedAny put] at mem
    apply Edge.grow _ step.toGrowth
    rcases List.mem_append.mp mem with old | new
    · exact valid.ranked _ old
    cases List.mem_singleton.mp new
    exact safe valid.ranked
  rw [raw.Tree.push_expr] at call
  obtain ⟨v,add,call⟩ := returned call
  cases Result.ok_injective call
  simp [footprint,cells,TablesUsed,Host.pushedAny add]
  omega

theorem emit {f pos depth} (call : raw.Tree.emit a f pos depth = .ok (n,b))
    (safe : Ranked a → Edge a f depth.val) : Spent a b 1 := by
  rw [raw.Tree.emit] at call
  exact push call safe

theorem group {id pos} (call : raw.Tree.group a id pos = .ok (n,b)) : Spent a b 1 := by
  rw [raw.Tree.group] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emit call (fun _ => trivial)
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emit call (fun _ => trivial)
  obtain ⟨o,_,call⟩ := returned call
  cases o
  · exact emit call (fun _ => trivial)
  obtain ⟨e,expr,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    cases h : e.form <;> simp [h] at copy <;> exact copy.1.symm
  subst f
  cases spread
  case true => exact emit call (fun _ => trivial)
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact push call (fun ok => ok.read (e := e) expr)

end RustM4.ParserRoom.Meter
