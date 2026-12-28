import Proofs.M4.RootDeferred

/-! Recording written rows, including a holder interleaved with
outputs, cannot change the ingress selected for the level. -/

namespace RustM4.Ownership.Enrollment

open Aeneas.Std katlang_kernel Access.Root
open scope.Level

variable (g : graph.Graph) (owner : graph.Instance) (output : Slice graph.Node)

private theorem before (limit : Usize) :
    ∀ (x : scope.Level) i, Returns (fun p : scope.Level × Usize => p.1.ingress = x.ingress)
      (rows_loop0_loop0 x owner output i limit) := by
  apply rows_loop0_loop0.fixpoint_induct owner output limit
    (motive := fun loop => ∀ (x : scope.Level) i, Returns (fun p : scope.Level × Usize => p.1.ingress = x.ingress) (loop x i))
  · frame_admissible
  · intro loop ih x i p run
    dsimp only at run
    split at run
    · split at run
      · obtain ⟨o,_,run⟩ := returned run
        obtain ⟨y,edit,run⟩ := returned run
        obtain ⟨j,_,run⟩ := returned run
        apply (ih y j p run).trans
        cases o with
        | none => cases Result.ok_injective edit; rfl
        | some n =>
          obtain ⟨v,_,edit⟩ := returned edit
          cases Result.ok_injective edit
          rfl
      · cases Result.ok_injective run; rfl
    · cases Result.ok_injective run; rfl

private theorem values :
    ∀ it (x : scope.Level), Returns (fun y : scope.Level => y.ingress = x.ingress) (scope.Level.rhs_loop it x owner) := by
  apply scope.Level.rhs_loop.fixpoint_induct owner
    (motive := fun loop => ∀ it (x : scope.Level), Returns (fun y : scope.Level => y.ingress = x.ingress) (loop it x))
  · frame_admissible
  · intro loop ih it x y run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some n =>
      obtain ⟨v,_,run⟩ := returned run
      exact ih j {x with written := v} y run

private theorem assignment (x : scope.Level) :
    Returns (fun y : scope.Level => y.ingress = x.ingress) (rhs x g owner) := by
  unfold rhs
  refine Deferred.observe fun _ => ?_
  refine Deferred.observe fun _ => ?_
  exact Deferred.observe fun it => values owner it x

private theorem groups :
    ∀ it (x : scope.Level) i, Returns (fun p : scope.Level × Usize => p.1.ingress = x.ingress) (rows_loop0 it x g owner output i) := by
  apply rows_loop0.fixpoint_induct g owner output
    (motive := fun loop => ∀ it (x : scope.Level) i, Returns (fun p : scope.Level × Usize => p.1.ingress = x.ingress) (loop it x i))
  · frame_admissible
  · intro loop ih it x i pair run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some m =>
      obtain ⟨p,_,run⟩ := returned run
      obtain ⟨a,_,run⟩ := returned run
      split at run
      · exact ih j x i pair run
      split at run
      · obtain ⟨⟨z,k⟩,part,run⟩ := returned run
        obtain ⟨y,r,run⟩ := returned run
        exact (ih j y k pair run).trans
          ((assignment g p.body z y r).trans (before owner output _ x i _ part))
      · exact ih j x i pair run
      · exact ih j x i pair run

private theorem lastRows :
    ∀ i (x : scope.Level), Returns (fun y : scope.Level => y.ingress = x.ingress) (rows_loop1 i x owner output) := by
  apply rows_loop1.fixpoint_induct owner output
    (motive := fun loop => ∀ i (x : scope.Level), Returns (fun y : scope.Level => y.ingress = x.ingress) (loop i x))
  · frame_admissible
  · intro loop ih i x y run
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some n =>
      obtain ⟨v,_,run⟩ := returned run
      obtain ⟨j,_,run⟩ := returned run
      exact ih j {x with written := v} y run

theorem rows_kept (x : scope.Level) :
    Returns (fun y : scope.Level => y.ingress = x.ingress) (rows x g owner) := by
  unfold rows
  intro y run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨output,_,run⟩ := returned run
  obtain ⟨it,_,run⟩ := returned run
  obtain ⟨⟨z,j⟩,built,run⟩ := returned run
  exact (lastRows owner output j z y run).trans (groups g owner output it x _ _ built)

end RustM4.Ownership.Enrollment
