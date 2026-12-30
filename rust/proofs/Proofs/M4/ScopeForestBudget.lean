import Proofs.M4.ScopeForestExpansion
import Proofs.M4.SourceStops

/-! No expansion size enters the premises. A registered signature
may serve many helpers. The list is included in the frontier only
once. Nested lists must have separate, in-range slots. The actual
source meter pays for the entries of all stored pattern vectors. -/

namespace RustM4.Ownership.HeadLists

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {front slots : List Nat} {cost : Nat → Nat}

def slotsOf (g : graph.Graph) := List.range g.patterns.val.length

structure Roots (g : graph.Graph) (front : List Nat) : Prop where
  reached : ∀ id, DeclaredHead g id → id.val ∈ front
  separate : (front ++ nested g (slotsOf g)).Nodup
  inside : front ++ nested g (slotsOf g) ⊆ slotsOf g

private theorem reserve (single : slots.Nodup) (cost : Nat → Nat) (front : List Nat) :
    total (fun i => if i ∈ front then cost i else 0) slots ≤ total cost front := by
  let chosen := slots.filter fun i => decide (i ∈ front)
  have part : chosen.Subperm front := by
    apply (single.filter _).subperm
    intro i mem
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  apply Nat.le_trans _ (subcost part cost)
  unfold chosen total
  clear part single
  induction slots with
  | nil => exact le_rfl
  | cons i slots ih =>
    by_cases h : i ∈ front <;> simp [h,ih]

theorem all_widths (g : graph.Graph) :
    total (width g) (slotsOf g) = (g.patterns.val.map fun v => v.val.length).sum := by
  unfold total
  congr 1
  apply List.ext_getElem
  · simp [slotsOf]
  intro j hj _
  have low : j < g.patterns.val.length := by simpa [slotsOf] using hj
  simp [slotsOf,width,row,List.getElem?_eq_getElem low]

theorem Roots.budget (h : Roots g front) {policy}
    (clear : Configured.Absent.initialFailure g policy = none) : ∃ cost, HeadBudget g cost := by
  have space : Available g front (slotsOf g) :=
    ⟨h.separate,h.inside,List.nodup_range,fun _ e => List.mem_range.mp e⟩
  obtain ⟨weight,totalSize,lists⟩ := space.account
  refine ⟨fun i => if i ∈ front then weight i else 0,?_,?_⟩
  · have all := (reserve space.once weight front).trans totalSize
    rw [all_widths] at all
    have size := (Configured.Absent.clear_iff.mp clear).2
    have := RustM3.Driver.platform
    simp only [Configured.Excess,Configured.bytes,HostRules.linkUnits] at size
    unfold slotsOf at all
    omega
  intro id active
  have here := h.reached id active
  obtain ⟨v,ps,read,tree,size⟩ := lists _ here
  exact ⟨ps,⟨v,read,tree⟩,by simp [here,size]⟩

end RustM4.Ownership.HeadLists
