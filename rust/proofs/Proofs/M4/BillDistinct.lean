import Proofs.M4.BillCore

/-! A selected row determines a position in the body table.
A nonempty assignment output then determines the position of its
member. Use the actual owner field to locate that member in exactly
one property list. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel Ownership RowStorage SourceImage.PropertyOwners

def Live (g : graph.Graph) (i : Nat) :=
  ∃ a, g.bodies.val[i]? = some a ∧ a.output.val ≠ 0

structure Safe (g : graph.Graph) : Prop where
  blank : Blank g
  physical : ∀ i, 0 < i → 0 ≤ rows g i
  references : ∀ i, Live g i → 0 ≤ members g i
  arms : ∀ i, 0 ≤ Bill.arms g i

variable {g : graph.Graph}

theorem located {α : Type} {xs : List α} (f : α → List Nat)
    {k i j : Nat} {a b : α} (once : (xs.flatMap f).count k ≤ 1)
    (left : xs[i]? = some a) (right : xs[j]? = some b)
    (one : k ∈ f a) (two : k ∈ f b) : i = j := by
  induction xs generalizing i j with
  | nil => simp at left
  | cons x xs ih =>
    rw [List.flatMap_cons,List.count_append] at once
    cases i <;> cases j
    · rfl
    · rename_i t
      have eq : x = a := Option.some.inj left
      subst x
      have := List.count_pos_iff.mpr one
      have : k ∈ xs.flatMap f :=
        List.mem_flatMap.mpr ⟨b,List.mem_of_getElem? (show xs[t]? = some b from right),two⟩
      have := List.count_pos_iff.mpr this
      omega
    · rename_i t
      have eq : x = b := Option.some.inj right
      subst x
      have := List.count_pos_iff.mpr two
      have : k ∈ xs.flatMap f :=
        List.mem_flatMap.mpr ⟨a,List.mem_of_getElem? (show xs[t]? = some a from left),one⟩
      have := List.count_pos_iff.mpr this
      omega
    exact congrArg Nat.succ (ih (by omega) left right)

theorem collected {α β : Type} {xs : List α} (f : α → List β)
    (each : ∀ (i : Nat) a, xs[i]? = some a → (f a).Nodup)
    (unique : ∀ (i j : Nat) a b, xs[i]? = some a → xs[j]? = some b →
      ∀ k ∈ f a, k ∈ f b → i = j) : (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨each 0 _ rfl,ih ?_ ?_,?_⟩
    · exact fun i a h => each (i+1) a h
    · intro i j a b l r k one two
      exact Nat.succ.inj (unique (i+1) (j+1) a b l r k one two)
    intro k hit y mem eq
    subst y
    obtain ⟨b,seen,two⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,atB⟩ := List.mem_iff_getElem?.mp seen
    exact Nat.zero_ne_add_one _ (unique 0 (j+1) x b rfl atB k hit two)

private theorem index {i : Nat} {a : graph.Algorithm} (read : g.bodies.val[i]? = some a) :
    ∃ j : graph.Instance, j.val = i := by
  have limit := ((List.getElem?_eq_some_iff.mp read).choose).trans_le g.bodies.property
  exact ⟨Usize.ofNatCore i (by simp [Usize.max,Usize.numBits] at limit ⊢; omega),rfl⟩

theorem properties (listed : Listed g) (distinct : SourceImage.PropertyOwners.Distinct g) :
    (g.bodies.val.flatMap (·.properties.val)).Nodup := by
  apply collected
  · intro i a read
    obtain ⟨j,rfl⟩ := index read
    exact distinct j a read
  intro i j a b read found k one two
  obtain ⟨l,rfl⟩ := index read
  obtain ⟨r,rfl⟩ := index found
  obtain ⟨p,h,own⟩ := listed.2 l a read k one
  obtain ⟨q,e,other⟩ := listed.2 r b found k two
  cases Option.some.inj (e.symm.trans h)
  rw [←own,←other]

end RustM4.Configured.Absent.Bill
