import Relations.M4.Force

/-! A frontier partitions the remaining classifications. Its height
bound charges one stack slot for the postponed alternative at each
strictly smaller open suffix. Each reconsideration consumes work. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel

abbrev SearchSpace := List Assignment
abbrev Goal := Marking → Prop

def Contains (pending : SearchSpace) (v : Marking) : Prop :=
  ∃ a ∈ pending, Extends a.values.val v

def shape (size : Nat) : SearchSpace → Prop
  | [] => True
  | a::xs => a.values.val.length = size ∧ holes a.values.val + xs.length ≤ size ∧ shape size xs

def weight (a : Assignment) : Nat := 3 ^ holes a.values.val

def mass (pending : SearchSpace) : Nat := (pending.map weight).sum

def compatible (goal : Goal) (pending : SearchSpace) : Goal :=
  fun v => goal v ∧ Contains pending v

def eligible (goal : Goal) (a : Assignment) : Goal :=
  fun v => goal v ∧ Extends a.values.val v

end RustM4.Support
