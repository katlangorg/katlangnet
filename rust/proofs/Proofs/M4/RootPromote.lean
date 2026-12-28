import Proofs.M4.RootDeferred

/-! Promotion and exclusion change the per-name tables. A successful
step preserves the entry under which the root was enlisted. -/

namespace RustM4.Ownership.Settlement

open Aeneas.Std katlang_kernel Access.Root Deferred

variable {α β : Type} {root : graph.Instance} {s : scope.Scopes}

theorem carry {P : β → Prop} {Q : α → Prop} {call : Result α}
    {next : α → Result β} (proof : RootIndex s root → Returns Q call)
    (h : RootIndex s root) (tail : ∀ a, Q a → Returns P (next a)) :
    Returns P (Aeneas.Std.bind call next) :=
  combine (proof h) tail

scoped macro "root_step" : tactic => `(tactic|
  first
  | (refine Deferred.final ?_; assumption)
  | (refine Deferred.observe ?_; port_arg)
  | split
  | simp only [uncurry_apply_pair,Function.uncurry_apply_pair])

theorem excluded (root : graph.Instance) (s : scope.Scopes) (id : graph.Instance) (n : graph.Name) :
    RootIndex s root → Returns (fun p => RootIndex p.2 root) (scope.Scopes.exclude s id n) := by
  intro h
  unfold scope.Scopes.exclude
  refine Deferred.observe ?_
  rintro ⟨_,_⟩
  refine Deferred.final ?_
  exact h.same rfl rfl rfl

theorem promoted (root : graph.Instance) (s : scope.Scopes) (id : graph.Instance) (v : scope.Binding) :
    RootIndex s root → Returns (fun t => RootIndex t root) (scope.Scopes.promote s id v) := by
  intro h
  unfold scope.Scopes.promote
  refine Deferred.observe ?_
  intro
  refine Deferred.final ?_
  exact h.same rfl rfl rfl

theorem each_input (root : graph.Instance) (g : graph.Graph) (id : graph.Instance) :
    ∀ it s, RootIndex s root → Returns (fun t => RootIndex t root)
      («structure».inputs.Facts.publish_inputs_loop it g s id) := by
  apply «structure».inputs.Facts.publish_inputs_loop.fixpoint_induct g id
    (motive := fun loop => ∀ it s, RootIndex s root → Returns (fun t => RootIndex t root) (loop it s))
  · frame_admissible
  · intro loop ih it s h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine carry (promoted root _ _ _) ?_ ?_; assumption; intro t k)
      | root_step

theorem published (root : graph.Instance) (f : «structure».Facts) (g : graph.Graph)
    (s : scope.Scopes) (id : graph.Instance) :
    RootIndex s root → Returns (fun t => RootIndex t root)
      («structure».inputs.Facts.publish_inputs f g s id) := by
  intro h
  unfold «structure».inputs.Facts.publish_inputs
  repeat' first | (apply each_input; exact h) | root_step

theorem votes (root : graph.Instance) (id : graph.Instance) :
    ∀ it s c, RootIndex s root → Returns (fun t => RootIndex t.1 root)
      («structure».inputs.Facts.detect_loop it s id c) := by
  apply «structure».inputs.Facts.detect_loop.fixpoint_induct id
    (motive := fun loop => ∀ it s c, RootIndex s root →
      Returns (fun t => RootIndex t.1 root) (loop it s c))
  · frame_admissible
  · intro loop ih it s c h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine carry (excluded root _ _ _) ?_ ?_; assumption; rintro ⟨_,_⟩ ok)
      | root_step

theorem detected (root : graph.Instance) (f : «structure».Facts) (g : graph.Graph)
    (s : scope.Scopes) (id : graph.Instance) (c : «structure».solve.Changes) :
    RootIndex s root → Returns (fun t => RootIndex t.2.1 root)
      («structure».inputs.Facts.detect f g s id c) := by
  intro h
  unfold «structure».inputs.Facts.detect
  repeat' first
    | (refine carry (votes root _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_⟩ ok)
    | (refine carry (published root _ _ _ _) ?_ ?_; assumption; intro _ ok)
    | root_step

end RustM4.Ownership.Settlement
