import Proofs.M4.BlockStack

/-! Scheduling a list first schedules its continuation, then the
expression that supplies one node. Scheduling a fresh property or
clause additionally reserves the empty output bundle. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {p q : Parser} {a b : raw.Tree} {s u : Stack} {xs : List Action}
  {x : Action} {r : Option raw.Node} {c d : Bool}

theorem Tail.expr {e} (call : Parser.expression p e = .ok q)
    (h : Tail p.tree p.stack d)
    (before : consumes (.Expr e) = c) (after : produces (.Expr e) = d)
    (empty : future (.Expr e) = []) (idle : reserved p.tree (.Expr e) = []) :
    Tail q.tree q.stack c := by
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact h.push push before after empty idle

theorem Carry.expr {e} (call : Parser.expression p e = .ok q)
    (h : Carry p.tree p.stack p.result)
    (before : consumes (.Expr e) = true) (after : produces (.Expr e) = true)
    (empty : future (.Expr e) = []) (idle : reserved p.tree (.Expr e) = []) :
    Carry q.tree q.stack q.result := by
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact h.push push before after empty idle

theorem Tail.plan {step} (call : Parser.body p step = .ok q)
    (h : Tail p.tree p.stack false) (before : consumes (.Body step) = c)
    (idle : reserved p.tree (.Body step) = []) : Tail q.tree q.stack c := by
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact h.push push before rfl rfl idle

theorem Tail.list {out lines} (call : Parser.expression p (.List out lines) = .ok q)
    (h : Tail p.tree p.stack false) : Tail q.tree q.stack false :=
  h.expr call rfl rfl rfl rfl

theorem Tail.fresh {step out}
    (make : raw.Tree.bundle a = .ok (out,p.tree))
    (call : Parser.body p step = .ok q)
    (h : Tail a p.stack false) (before : consumes (.Body step) = false)
    (reservedRow : reserved p.tree (.Body step) = [out.val]) :
    Tail q.tree q.stack false := by
  obtain ⟨xs,prior,ok,t⟩ := h
  obtain ⟨mid,blank,free⟩ := new_rows make ok
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨_,Targets.pushed prior push,blank.schedule free mid _ reservedRow rfl,t.prepend before rfl⟩

theorem Start.consume {n out} (h : Start p x) (need : consumes x = true)
    (rest : produces x = false) (read : Parser.last p = .ok n)
    (call : raw.Tree.put p.tree out n = .ok b) :
    Tail b p.stack false := by
  obtain ⟨xs,prior,ok,t,v⟩ := h
  rw [rest] at t
  have avail := (v need).last read
  refine ⟨xs,prior,(put call).consume ok.tail ?_,t⟩
  apply avail.move (fun _ _ hit => hit)
  intro j f
  refine ⟨f.1,fun mem => f.2 ?_⟩
  rw [pool_cons]
  exact List.mem_append_right _ mem

end RustM4.ParserRoom.Blocks
