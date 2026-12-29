import Proofs.M4.UseStack

/-! Continuations with no saved operands. All checks on these frames
depend only on the kind of action, not the current contents. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser
open Blocks (consumes produces future reserved direct Typed Register Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {r : Option raw.Node} {c d : Bool}

theorem Tail.expr {e} (call : Parser.expression p e = .ok q)
    (h : Tail p.tree p.stack d)
    (before : consumes (.Expr e) = c) (after : produces (.Expr e) = d)
    (empty : future (.Expr e) = []) (idle : reserved p.tree (.Expr e) = [])
    (plain : ∀ z : Space, z.frame (.Expr e) = True) :
    Tail q.tree q.stack c := by
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact h.push push before after empty idle (fun _ _ => by rw [plain];trivial)

theorem Carry.expr {e} (call : Parser.expression p e = .ok q)
    (h : Carry p.tree p.stack p.result)
    (before : consumes (.Expr e) = true) (after : produces (.Expr e) = true)
    (empty : future (.Expr e) = []) (idle : reserved p.tree (.Expr e) = [])
    (plain : ∀ z : Space, z.frame (.Expr e) = True) :
    Carry q.tree q.stack q.result := by
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact h.push push before after empty idle (fun _ _ => by rw [plain];trivial)

theorem Tail.plan {step} (call : Parser.body p step = .ok q)
    (h : Tail p.tree p.stack false) (before : consumes (.Body step) = c)
    (idle : reserved p.tree (.Body step) = [])
    (plain : ∀ z : Space, z.frame (.Body step) = True) : Tail q.tree q.stack c := by
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact h.push push before rfl rfl idle (fun _ _ => by rw [plain];trivial)

theorem Tail.list {out lines} (call : Parser.expression p (.List out lines) = .ok q)
    (h : Tail p.tree p.stack false) : Tail q.tree q.stack false :=
  h.expr call rfl rfl rfl rfl (fun _ => rfl)

end RustM4.ParserRoom.Uses
