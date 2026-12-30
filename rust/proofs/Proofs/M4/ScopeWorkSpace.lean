import Proofs.M4.ScopeRowSpace

/-! A second estimate for the 64-bit source path, independent of
row sharing. Charge every use the maximum width of an entire row.
The initial meter limits the number of bodies and member slots that
can incur the charge. Arms have their own construction bound. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Configured

variable {g : graph.Graph} {policy : budget.Policy}

private theorem holder_cost (width : ∀ k, rowWidth g k ≤ 134217728)
    (xs : List graph.Member) : total (fromHolder g) xs ≤ 134217728 * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons m xs ih =>
    have h : fromHolder g m ≤ 134217728 := by
      unfold fromHolder
      split
      · exact Nat.zero_le _
      split
      · exact Nat.zero_le _
      split
      · exact width _
      exact Nat.zero_le _
    rw [show total (fromHolder g) (m::xs) = fromHolder g m + total (fromHolder g) xs by
      simp [total],List.length_cons]
    omega

private theorem stack_cost (width : ∀ k, rowWidth g k ≤ 134217728)
    (xs : List graph.Algorithm) (arms : ∀ a ∈ xs, a.arms.val.length ≤ 4294967296) :
    total (bodyCost g) xs ≤ ((2 * 134217728 + 4294967296 : Nat) * xs.length +
      134217729 * total propertyCount xs : Nat) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have tail := ih (fun x mem => arms x (List.mem_cons_of_mem _ mem))
    have cap := arms a (List.mem_cons_self ..)
    have opens := width a.opens
    have rows := width a.output
    have members := holder_cost width a.properties.val
    rw [show total (bodyCost g) (a::xs) = bodyCost g a + total (bodyCost g) xs by
      simp [total],List.length_cons,
      show total propertyCount (a::xs) = propertyCount a + total propertyCount xs by simp [total]]
    simp only [bodyCost,rowCount,propertyCount] at tail ⊢
    omega

theorem stack_of_arms (wide : Usize.max = U64.max)
    (clear : Absent.initialFailure g policy = none)
    (placed : Distributed g) (arms : ∀ a ∈ g.bodies.val, a.arms.val.length ≤ 4294967296) :
    StackSpace g := by
  have limit := (Absent.clear_iff.mp clear).2
  simp only [Excess,bytes,HostRules.nodeUnits,HostRules.linkUnits] at limit
  have width (k : graph.Rows) : rowWidth g k ≤ 134217728 := by
    have bound := RowStorage.paid g (ids := [k.val]) (by simp)
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at bound
    change rowWidth g k ≤ _ at bound
    omega
  have cost := stack_cost width g.bodies.val arms
  rw [show total propertyCount g.bodies.val = g.members.val.length from placed] at cost
  unfold StackSpace
  rw [wide,U64.max_eq]
  omega

end RustM4.Ownership
