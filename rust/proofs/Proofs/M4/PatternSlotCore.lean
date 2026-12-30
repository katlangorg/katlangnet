import Proofs.M4.AssignmentFlow

/-! A pending clause carries a list returned by signature checking.
A closing pattern carries the nested list as well as the destination.
Track the nested address until the group itself is published. -/

namespace RustM4.ParserRoom.PatternSlots

open Aeneas.Std katlang_kernel RustM3 parser

def Nested (n : Nat) : raw.Pattern → Prop
  | .Sequence i _ | .List i _ => i.val < n
  | _ => True

def Saved (n : Nat) : Action → Prop
  | .Body (.Clause c) => c.start.parameters.val < n
  | .Pattern (.Close _ items ..) => items.val < n
  | _ => True

def Group (n : Nat) (cs : raw.Clauses) :=
  ∀ c ∈ cs.branches.val, c.parameters.val < n

structure Valid (a : raw.Tree) : Prop where
  nested : ∀ ps ∈ a.patterns.val, ∀ x ∈ ps.val, Nested a.patterns.val.length x
  groups : ∀ cs ∈ a.groups.val, Group a.patterns.val.length cs

def StackOk (n : Nat) (s : Stack) :=
  ∃ xs, Machine.Pending s xs ∧ ∀ x ∈ xs, Saved n x

structure Keeps (a b : raw.Tree) : Prop where
  size : a.patterns.val.length ≤ b.patterns.val.length
  valid : Valid a → Valid b

structure Flow (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) : Prop where
  tree : Keeps a b
  frames : StackOk a.patterns.val.length s → StackOk b.patterns.val.length u

variable {a b k : raw.Tree} {s u v : Stack} {x : Action} {m n : Nat}

theorem Nested.later {pat} (ok : Nested m pat) (le : m ≤ n) : Nested n pat := by
  cases pat <;> first | exact trivial | exact Nat.lt_of_lt_of_le ok le

theorem Saved.later (ok : Saved m x) (le : m ≤ n) : Saved n x := by
  cases x with
  | Pattern t => cases t <;> first | exact trivial | exact Nat.lt_of_lt_of_le ok le
  | Body d => cases d <;> first | exact trivial | exact Nat.lt_of_lt_of_le ok le
  | _ => exact trivial

theorem StackOk.later (ok : StackOk m s) (le : m ≤ n) : StackOk n s := by
  obtain ⟨xs,prior,all⟩ := ok
  exact ⟨_,prior,fun _ hit => (all _ hit).later le⟩

theorem StackOk.push (ok : StackOk m s) (call : Stack.push s x = .ok u)
    (ready : Saved m x) : StackOk m u := by
  obtain ⟨xs,prior,all⟩ := ok
  exact ⟨_,Targets.pushed prior call,List.forall_mem_cons.mpr ⟨ready,all⟩⟩

theorem StackOk.pop (ok : StackOk m s) (call : Stack.pop s = .ok (some x,u)) :
    StackOk m u ∧ Saved m x := by
  obtain ⟨xs,prior,all⟩ := ok
  cases xs with
  | nil => rw [Machine.done prior] at call;cases Result.ok_injective call
  | cons y ys =>
    obtain ⟨_,get,next⟩ := Machine.pop prior
    cases Result.ok_injective (get.symm.trans call)
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
    exact ⟨⟨ys,next,rest⟩,first⟩

theorem Keeps.same (ps : b.patterns = a.patterns) (gs : b.groups = a.groups) : Keeps a b := by
  refine ⟨by rw [ps],fun old => ?_⟩
  constructor
  · rw [ps];exact old.nested
  rw [gs,ps];exact old.groups

theorem Keeps.refl (a) : Keeps a a := ⟨le_rfl,id⟩

theorem Keeps.trans (one : Keeps a b) (two : Keeps b k) : Keeps a k :=
  ⟨one.size.trans two.size,two.valid ∘ one.valid⟩

theorem Flow.refl (a s) : Flow a s a s := ⟨.refl _,id⟩

theorem Flow.trans (ab : Flow a s b u) (bc : Flow b u k v) : Flow a s k v :=
  ⟨ab.tree.trans bc.tree,bc.frames ∘ ab.frames⟩

theorem Keeps.flow (h : Keeps a b) (s) : Flow a s b s :=
  ⟨h,fun ok => ok.later h.size⟩

end RustM4.ParserRoom.PatternSlots
