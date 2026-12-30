import Proofs.M4.OperandCore

/-! The value register and the operands suspended on the active
stack survive every append. A retired frame has no right to supply
an operand to the next dispatch. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

open expression

def SupplyOk (a : raw.Tree) : Supply → Prop
  | .Call i => Inside a i
  | .Member i _ j _ | .SpreadReceiver i j _ => Inside a i ∧ Inside a j

def DelimitedOk (a : raw.Tree) : Delimited → Prop
  | .Arguments how | .Trailing how => SupplyOk a how
  | _ => True

def Saved (a : raw.Tree) : Action → Prop
  | .Expr (.Binary i _) | .Expr (.Compare i ..) | .Expr (.Retired i _) => Inside a i
  | .Expr (.Brackets lhs ..) => ∀ n ∈ lhs, Inside a n
  | .Expr (.Body how ..) => DelimitedOk a how
  | _ => True

theorem Change.supply {how} (h : Change a b) (old : SupplyOk a how) : SupplyOk b how := by
  cases how with
  | Call => exact Inside.later old h.grows
  | Member | SpreadReceiver => exact ⟨old.1.later h.grows,old.2.later h.grows⟩

theorem Change.delimited {how} (h : Change a b) (old : DelimitedOk a how) :
    DelimitedOk b how := by
  cases how <;> first | exact trivial | exact h.supply old

theorem Change.saved (h : Change a b) (old : Saved a x) : Saved b x := by
  cases x with
  | Expr e =>
    cases e with
    | Body => exact h.delimited old
    | Brackets => exact fun _ mem => Inside.later (old _ mem) h.grows
    | _ => first | exact trivial | exact Inside.later old h.grows
  | _ => exact trivial

structure State (a : raw.Tree) (s : parser.Stack) (o : Option raw.Node) : Prop where
  tree : Safe a
  result : ∀ n ∈ o, Inside a n
  frames : ∃ xs, Machine.Pending s xs ∧ ∀ x ∈ xs, Saved a x

abbrev Valid (p : Parser) := State p.tree p.stack p.result

variable {o : Option raw.Node}

theorem State.push (ok : State a s o) (step : parser.Stack.push s x = .ok u)
    (safe : Saved a x) : State a u o := by
  obtain ⟨_,prior,all⟩ := ok.frames
  exact ⟨ok.tree,ok.result,_,Targets.pushed prior step,List.forall_mem_cons.mpr ⟨safe,all⟩⟩

theorem State.pop (ok : State a s o) (step : parser.Stack.pop s = .ok (some x,u)) :
    State a u o ∧ Saved a x := by
  obtain ⟨xs,prior,all⟩ := ok.frames
  cases xs with
  | nil => rw [Machine.done prior] at step;cases Result.ok_injective step
  | cons y ys =>
    obtain ⟨_,get,next⟩ := Machine.pop prior
    cases Result.ok_injective (get.symm.trans step)
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
    exact ⟨⟨ok.tree,ok.result,ys,next,rest⟩,first⟩

theorem State.move (ok : State a s o) (h : Change a b) : State b s o := by
  obtain ⟨xs,stack,all⟩ := ok.frames
  exact ⟨h.safe ok.tree,fun _ m => (ok.result _ m).later h.grows,
    xs,stack,fun _ m => h.saved (all _ m)⟩

theorem State.store (ok : State a s o) (h : Change a b ∧ Inside b n) :
    State b s (some n) := by
  have next := ok.move h.1
  exact ⟨next.tree,by simpa using h.2,next.frames⟩

theorem last (ok : Valid p) (answer : Parser.last p = .ok n) : Inside p.tree n := by
  rw [Parser.last] at answer
  cases h : p.result with
  | none => simp [h] at answer
  | some i =>
    rw [h] at answer
    cases Result.ok_injective answer
    exact ok.result _ h

theorem expr {e} (ok : Valid p) (safe : Saved p.tree (.Expr e))
    (run : Parser.expression p e = .ok q) : Valid q := by
  rw [Parser.expression] at run
  obtain ⟨_,step,run⟩ := returned run
  cases Result.ok_injective run
  exact ok.push step safe

end RustM4.ParserRoom.Operands
