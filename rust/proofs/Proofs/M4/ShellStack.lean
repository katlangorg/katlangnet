import Proofs.M4.ShellFresh

/-! Address obligations on callbacks. The assignment writer and the
scope that will declare it are both checked. An expression delimiter
can turn a previously allocated scope into a block. -/

namespace RustM4.ParserRoom.Shells

open Aeneas.Std katlang_kernel RustM3 parser

def Saved (a : raw.Tree) : Action → Prop
  | .Expr (.Body _ i _) => Free a i.val
  | .Body (.Scope k) => Free a k.body.val
  | .Body (.Assignment k) => Free a k.scope.body.val
  | _ => True

variable {a b c : raw.Tree} {s u v : Stack} {x : Action}

theorem Carries.saved (f : Carries a b) (h : Saved a x) : Saved b x := by
  cases x with
  | Expr e => cases e <;> first | exact f _ h | exact trivial
  | Body d => cases d <;> first | exact f _ h | exact trivial
  | Pattern | Exit => exact trivial

structure State (a : raw.Tree) (s : Stack) : Prop where
  tree : Ready a
  frames : ∃ xs, Machine.Pending s xs ∧ ∀ x ∈ xs, Saved a x

theorem State.push (ok : State a s) (call : Stack.push s x = .ok u)
    (safe : Saved a x) : State a u := by
  obtain ⟨_,prior,all⟩ := ok.frames
  exact ⟨ok.tree,_,Targets.pushed prior call,List.forall_mem_cons.mpr ⟨safe,all⟩⟩

theorem State.pop (ok : State a s) (call : Stack.pop s = .ok (some x,u)) :
    State a u ∧ Saved a x := by
  obtain ⟨xs,prior,all⟩ := ok.frames
  cases xs with
  | nil => rw [Machine.done prior] at call;cases Result.ok_injective call
  | cons y ys =>
    obtain ⟨_,get,next⟩ := Machine.pop prior
    cases Result.ok_injective (get.symm.trans call)
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
    exact ⟨⟨ok.tree,ys,next,rest⟩,first⟩

def Moves (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) :=
  State a s → State b u ∧ Carries a b

theorem Moves.refl (a s) : Moves a s a s := fun ok => ⟨ok,fun _ h => h⟩

theorem Moves.trans (ab : Moves a s b u) (bc : Moves b u c v) : Moves a s c v := by
  intro h
  obtain ⟨mid,f⟩ := ab h
  obtain ⟨final,g⟩ := bc mid
  exact ⟨final,fun i h => g i (f i h)⟩

theorem Advance.moves (ab : Advance a b) (s : Stack) : Moves a s b s := by
  intro h
  obtain ⟨xs,prior,all⟩ := h.frames
  exact ⟨⟨ab.valid h.tree,xs,prior,fun y m => ab.free.saved (all y m)⟩,ab.free⟩

theorem Moves.push (x : Action) (call : Stack.push s x = .ok u)
    (safe : Saved a x) : Moves a s a u := fun h => ⟨h.push call safe,fun _ clear => clear⟩

theorem Moves.old {i} (m : Moves a s b u) (ok : State a s) (clear : Free a i) :
    Free b i := (m ok).2 _ clear

end RustM4.ParserRoom.Shells
