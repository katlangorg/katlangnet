import Proofs.M4.ScopeBudget

/-! A row can contribute once to the body's own work and again at
the assignment that holds it. An empty sentinel is shared freely.
Clause arms are charged to the bodies they enter. -/

namespace RustM4.Ownership.RowStorage

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {xs : List graph.Algorithm}

def lengthAt (g : graph.Graph) (i : Nat) :=
  ((g.rows.val[i]?).map (·.val.length)).getD 0

def used (g : graph.Graph) (k : graph.Rows) :=
  if rowWidth g k = 0 then [] else [k.val]

def owned (g : graph.Graph) (a : graph.Algorithm) :=
  used g a.opens ++ used g a.output

def held (g : graph.Graph) (m : graph.Member) : List Nat :=
  match g.members.val[m.val]? with
  | none => []
  | some prop =>
    match g.bodies.val[prop.body.val]? with
    | none => []
    | some body =>
      if (beforeAssignment body).isSome then used g body.output else []

def spliced (g : graph.Graph) (a : graph.Algorithm) := a.properties.val.flatMap (held g)

def branches (a : graph.Algorithm) := a.arms.val.map fun b => b.body.val

theorem used_width (g : graph.Graph) (k : graph.Rows) :
    total (lengthAt g) (used g k) = rowWidth g k := by
  unfold used
  split
  · rename_i eq
    exact eq.symm
  simp [total,lengthAt,rowWidth]

theorem held_width (g : graph.Graph) (m : graph.Member) :
    total (lengthAt g) (held g m) = fromHolder g m := by
  cases get : g.members.val[m.val]? with
  | none => simp [held,fromHolder,get,total]
  | some p =>
    cases read : g.bodies.val[p.body.val]? with
    | none => simp [held,fromHolder,get,read,total]
    | some a =>
      simp only [held,fromHolder,get,read]
      split
      · exact used_width _ _
      rfl

private theorem rights (g : graph.Graph) (ms : List graph.Member) :
    total (lengthAt g) (ms.flatMap (held g)) = total (fromHolder g) ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons,show total (lengthAt g) (held g m ++ ms.flatMap (held g)) =
      total (lengthAt g) (held g m) + total (lengthAt g) (ms.flatMap (held g)) by simp [total]]
    rw [held_width,ih]
    simp [total]

private theorem join {α} (cost : α → Nat) (l r : List α) :
    total cost (l ++ r) = total cost l + total cost r := by simp [total]

theorem bill (g : graph.Graph) (xs : List graph.Algorithm) :
    total (bodyCost g) xs =
      total (lengthAt g) (xs.flatMap (owned g)) + total (lengthAt g) (xs.flatMap (spliced g)) +
      total propertyCount xs + (xs.flatMap branches).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [show total (bodyCost g) (a::xs) = bodyCost g a + total (bodyCost g) xs by simp [total],
      ih,show total propertyCount (a::xs) = propertyCount a + total propertyCount xs by simp [total]]
    simp only [List.flatMap_cons,join,owned,spliced,used_width,rights,List.length_append,
      bodyCost,rowCount,propertyCount]
    rw [show (branches a).length = a.arms.val.length by simp [branches]]
    omega

end RustM4.Ownership.RowStorage
