import Proofs.M4.IngressEnter

/-! No later task can enlist the root again. A repeated entry is
discarded before registration. A visit can extend the occurrence list
of the root itself without changing how it was introduced. -/

namespace RustM4.Ownership.Enrollment

open Aeneas.Std katlang_kernel Access.Root

variable {g : graph.Graph} {root : graph.Instance} {x y : scope.Builder}

private theorem visit {n : graph.Node} {r : scope.Occurrence} (prior : RootIndex x.scopes root)
    (run : scope.Builder.visit x g n r = .ok y) : RootIndex y.scopes root := by
  unfold scope.Builder.visit at run
  obtain ⟨⟨_,back⟩,_,run⟩ := returned run
  obtain ⟨⟨o,put⟩,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some slot =>
    cases slot
    case some => cases Result.ok_injective run; exact prior.same rfl rfl rfl
    obtain ⟨⟨l,editBack⟩,editAt,run⟩ := returned run
    obtain ⟨v,_,run⟩ := returned run
    obtain ⟨a,_,run⟩ := returned run
    have old : RootIndex {x.scopes with sites := back (put (some (some r)))} root :=
      prior.same rfl rfl rfl
    have head := old.edit editAt {l with occurrences := v} rfl
    generalize a.term = term at run
    cases term
    case Block =>
      cases op : r.in_open <;> rw [op] at run <;> rw [begins run] <;> exact head
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact head

theorem step {task : scope.Task} (prior : RootIndex x.scopes root)
    (run : scope.Builder.step x g task = .ok y) : RootIndex y.scopes root := by
  unfold scope.Builder.step at run
  cases task with
  | Enter e => exact entered (.inl prior) run
  | Visit => exact visit prior run
  | Children =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    rcases o with _|⟨_,_⟩
    · cases Result.ok_injective run; exact prior
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact prior

theorem later (g : graph.Graph) (root : graph.Instance) :
    ∀ x : scope.Builder, RootIndex x.scopes root →
      Returns (fun p : scope.Scopes × prelude.Prelude => RootIndex p.1 root)
        (scope.Builder.run_loop x g) := by
  apply scope.Builder.run_loop.fixpoint_induct g
    (motive := fun loop => ∀ x : scope.Builder, RootIndex x.scopes root →
      Returns (fun p : scope.Scopes × prelude.Prelude => RootIndex p.1 root) (loop x))
  · frame_admissible
  · intro loop ih x prior p run
    dsimp only at run
    obtain ⟨⟨o,w⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact prior
    | some task =>
      obtain ⟨y,action,run⟩ := returned run
      exact ih y (step (x := {x with work := w}) prior action) p run

end RustM4.Ownership.Enrollment
