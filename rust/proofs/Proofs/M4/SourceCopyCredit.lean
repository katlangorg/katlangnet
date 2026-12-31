import Proofs.M4.SourceCopyEnter

/-! Only the first reach of a body schedules its text. Charge that
work from a finite list of eligible bodies. Entering an already known
body never calls for a second copy of its text, even from a block
inside an expression. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel materialization.copy

abbrev Step := materialization.copy.Task

def work (cost : Step → Nat) (xs : List Step) := (xs.map fun x => cost x + 1).sum

def reserve (cost : Step → Nat) (is₀ : List graph.Instance) :=
  (is₀.map fun i => cost (.Body i) + 2).sum

def Covered (c : Copies) (domain unpaid : List graph.Instance) : Prop :=
  ∀ i ∈ domain, i ∈ unpaid ∨ ∃ j, Ownership.Entry c.bodies i 0#usize j

variable {g h : graph.Graph} {c d : Copies} {xs : List Step}
    {domain unpaid js : List graph.Instance}

theorem stack_size (cost : Step → Nat) (ys : List Step) : ys.length ≤ work cost ys := by
  induction ys with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    simp only [work,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

private theorem scheduled (cost : Step → Nat) (ys : List graph.Instance) (xs : List Step) :
    work cost (ys.reverse.map materialization.copy.Task.Body ++ xs) + ys.length =
      reserve cost ys + work cost xs := by
  induction ys generalizing xs with
  | nil => simp [work,reserve]
  | cons i ys ih =>
    rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,
      List.singleton_append,List.length_cons]
    have rest := ih (.Body i :: xs)
    simp only [work,reserve,List.map_cons,List.sum_cons] at rest ⊢
    omega

theorem transfer (cost : Step → Nat) (prior : Covered c domain unpaid)
    (step : Enqueued g c h d xs js) (valid : js ⊆ domain) (once : js.Nodup) :
    ∃ left, Covered d domain left ∧ left ⊆ unpaid ∧
      reserve cost left + work cost (js.reverse.map materialization.copy.Task.Body ++ xs) +
        js.length = reserve cost unpaid + work cost xs := by
  have part : js.Subperm unpaid := by
    apply once.subperm
    intro i hit
    exact (prior _ (valid hit)).resolve_right (step.fresh i hit).1
  obtain ⟨_,order,short⟩ := part
  obtain ⟨left,perm⟩ := short.exists_perm_append
  have split := perm.trans (order.append_right left)
  refine ⟨left,?_,fun _ m => split.symm.subset (List.mem_append_right _ m),?_⟩
  · intro i mem
    rcases prior i mem with due | ⟨j,old⟩
    · rcases List.mem_append.mp (split.subset due) with added | keep
      · exact .inr (step.fresh i added).2
      exact .inl keep
    exact .inr ⟨j,step.old i j old⟩
  have eq : reserve cost unpaid = reserve cost js + reserve cost left := by
    unfold reserve
    rw [(split.map _).sum_eq,List.map_append,List.sum_append]
  rw [Nat.add_assoc,scheduled,eq]
  omega

end RustM4.Clauses.CopyWalk
