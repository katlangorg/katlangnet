import Proofs.M4.MeterFees

/-! Measure the exact pending portion of the physical stack.
Retained but inactive slots contribute nothing to future work. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

variable {z : parser.Stack}

def Flow (a : raw.Tree) (s : parser.Stack) (b : raw.Tree) (u : parser.Stack) (i : Nat) :=
  ∀ xs, Machine.Pending s xs → ∃ ys, Machine.Pending u ys ∧ Balance a xs b ys i

theorem Spent.flow (h : Spent a b i) (s) : Flow a s b s i :=
  fun xs stack => ⟨xs,stack,pay (h _) le_rfl⟩

theorem Flow.refl (a s) : Flow a s a s 0 := (Spent.refl a).flow s

theorem Flow.trans (ab : Flow a s b u i) (bc : Flow b u c z j) : Flow a s c z (i+j) := by
  intro xs stack
  obtain ⟨ys,mid,one⟩ := ab xs stack
  obtain ⟨zs,after,two⟩ := bc ys mid
  exact ⟨zs,after,one.trans two⟩

theorem Flow.raise (h : Flow a s b u i) (bound : i ≤ j) : Flow a s b u j := by
  intro xs stack
  obtain ⟨ys,next,step⟩ := h xs stack
  exact ⟨ys,next,step.raise bound⟩

theorem Flow.plan (a : raw.Tree) (call : parser.Stack.push s x = .ok u)
    (none : key x = []) : Flow a s a u (fee x) := by
  intro xs stack
  refine ⟨_,Targets.pushed stack call,?_⟩
  intro valid
  rw [cons _ _ _ none]
  simp only [keys,List.flatMap_cons,none,List.nil_append] at valid ⊢
  exact ⟨valid,Nat.add_le_add_left (due_bounds x xs).2 _⟩

theorem expression {e} (call : Parser.expression p e = .ok q) :
    Flow p.tree p.stack q.tree q.stack (fee (.Expr e)) := by
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact .plan _ push rfl

theorem plan {step} (call : Parser.body p step = .ok q) (none : key (.Body step) = []) :
    Flow p.tree p.stack q.tree q.stack (fee (.Body step)) := by
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact .plan _ push none

theorem schedule {step} (call : patterns.Parser.schedule_pattern p step = .ok q) :
    Flow p.tree p.stack q.tree q.stack (fee (.Pattern step)) := by
  rw [patterns.Parser.schedule_pattern] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact .plan _ push rfl

end RustM4.ParserRoom.Meter
