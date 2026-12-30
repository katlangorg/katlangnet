import Proofs.M4.PatternClaimFlow

/-! A body owns two bundle addresses. The output address is either
new or reserved by a property, clause or assignment callback. Adopting
a block discards the reservation. Use a signed balance so an individual
step does not need a well-formedness hypothesis about its input. -/

namespace RustM4.ParserRoom.Bundles

open Aeneas.Std katlang_kernel RustM3 parser

abbrev Key := Option raw.Bundle

def held : Action → Key
  | .Body (.Property _ _ _ _ k) => some k
  | .Body (.Clause c) => some c.rows
  | .Body (.Assignment a) => some a.rows
  | _ => none

def pair (s : raw.Scope) : List Nat := [s.opens.val,s.output.val]

def owned (a : raw.Tree) := a.bodies.val.flatMap pair

def ticket (i : Nat) (k : Key) : Int := ((k.toList.map (·.val)).count i : Nat)

def balance (a : raw.Tree) (i : Nat) : Int :=
  (if i < a.bundles.val.length then 1 else 0) - ((owned a).count i : Int)

def reserve (xs : List Action) (i : Nat) : Int :=
  ((xs.flatMap fun x => (held x).toList.map (·.val)).count i : Int)

def Step (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) (k : Key) : Prop :=
  ∀ xs, Machine.Pending s xs → ∃ ys, Machine.Pending u ys ∧
    ∀ i, balance a i - reserve xs i ≤ balance b i - reserve ys i + ticket i k

def Write (a b : raw.Tree) (k : Key) : Prop :=
  ∀ i, balance a i ≤ balance b i + ticket i k

variable {a b c : raw.Tree} {s u v : Stack} {k : Key} {x : Action}

theorem ticket_none (i) : ticket i none = 0 := by simp [ticket]

theorem reserve_cons (x xs i) : reserve (x::xs) i = ticket i (held x) + reserve xs i := by
  simp only [reserve,ticket,List.flatMap_cons,List.count_append,Nat.cast_add]

theorem Write.idle (same : owned a = owned b) (le : a.bundles.val.length ≤ b.bundles.val.length) :
    Write a b none := by
  intro i
  simp only [balance,same,ticket_none]
  split_ifs <;> omega

theorem Write.flow (step : Write a b k) (s : Stack) : Step a s b s k := by
  intro xs prior
  exact ⟨xs,prior,fun i => by have := step i; omega⟩

theorem Step.trans (one : Step a s b u k) (two : Step b u c v none) : Step a s c v k := by
  intro xs before
  obtain ⟨ys,mid,first⟩ := one xs before
  obtain ⟨zs,done,last⟩ := two ys mid
  refine ⟨zs,done,?_⟩
  intro i
  have := first i
  have := last i
  rw [ticket_none] at this
  omega

theorem Step.after (one : Step a s b u none) (two : Step b u c v k) : Step a s c v k := by
  intro xs before
  obtain ⟨ys,mid,first⟩ := one xs before
  obtain ⟨zs,done,last⟩ := two ys mid
  refine ⟨zs,done,?_⟩
  intro i
  have := first i
  rw [ticket_none] at this
  have := last i
  omega

theorem push (a) (call : Stack.push s x = .ok u) : Step a s a u (held x) := by
  intro xs prior
  exact ⟨_,Targets.pushed prior call,fun i => by rw [reserve_cons]; omega⟩

end RustM4.ParserRoom.Bundles
