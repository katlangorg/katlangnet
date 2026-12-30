import Proofs.M4.SettlementActions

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

namespace Trace

theorem thread {P : β → Prop} {Q : α → Prop} {call : Result α} {pre : Prop}
    {next : α → Result β} (proof : pre → Returns Q call)
    (h : pre) (tail : ∀ a, Q a → Returns P (next a)) :
    Returns P (Aeneas.Std.bind call next) :=
  combine (proof h) tail

end Trace

namespace UpdateTrace

open Trace (thread)

theorem excluded (origin : scope.Scopes) (s : scope.Scopes) (id : graph.Instance) (n : graph.Name) :
    Updates s origin → Returns (fun p => Updates p.2 origin) (scope.Scopes.exclude s id n) := by
  rintro h ⟨_,_⟩ call
  unfold scope.Scopes.exclude at call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  exact h.excluded write

theorem promoted (origin : scope.Scopes) (s : scope.Scopes) (id : graph.Instance) (v : scope.Binding) :
    Updates s origin → Returns (fun t => Updates t origin) (scope.Scopes.promote s id v) := by
  intro h t call
  unfold scope.Scopes.promote at call
  obtain ⟨_,write,call⟩ := returned call
  cases Result.ok_injective call
  exact h.promoted write

theorem each_input (origin : scope.Scopes) (g : graph.Graph) (id : graph.Instance) :
    ∀ it s, Updates s origin → Returns (fun t => Updates t origin)
      («structure».inputs.Facts.publish_inputs_loop it g s id) := by
  apply «structure».inputs.Facts.publish_inputs_loop.fixpoint_induct g id
    (motive := fun loop => ∀ it s, Updates s origin → Returns (fun t => Updates t origin) (loop it s))
  · frame_admissible
  · intro loop ih it s h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine thread (promoted origin _ _ _) ?_ ?_; assumption; intro t k)
      | root_step

theorem published (origin : scope.Scopes) (f : «structure».Facts) (g : graph.Graph)
    (s : scope.Scopes) (id : graph.Instance) :
    Updates s origin → Returns (fun t => Updates t origin)
      («structure».inputs.Facts.publish_inputs f g s id) := by
  intro h
  unfold «structure».inputs.Facts.publish_inputs
  repeat' first | (apply each_input; exact h) | root_step

theorem votes (origin : scope.Scopes) (id : graph.Instance) :
    ∀ it s c, Updates s origin → Returns (fun t => Updates t.1 origin)
      («structure».inputs.Facts.detect_loop it s id c) := by
  apply «structure».inputs.Facts.detect_loop.fixpoint_induct id
    (motive := fun loop => ∀ it s c, Updates s origin →
      Returns (fun t => Updates t.1 origin) (loop it s c))
  · frame_admissible
  · intro loop ih it s c h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine thread (excluded origin _ _ _) ?_ ?_; assumption; rintro ⟨_,_⟩ ok)
      | root_step

theorem detected (origin : scope.Scopes) (f : «structure».Facts) (g : graph.Graph)
    (s : scope.Scopes) (id : graph.Instance) (c : «structure».solve.Changes) :
    Updates s origin → Returns (fun t => Updates t.2.1 origin)
      («structure».inputs.Facts.detect f g s id c) := by
  intro h
  unfold «structure».inputs.Facts.detect
  repeat' first
    | (refine thread (votes origin _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_⟩ ok)
    | (refine thread (published origin _ _ _ _) ?_ ?_; assumption; intro _ ok)
    | root_step

end UpdateTrace

namespace Trace

theorem excluded (origin : scope.Scopes) (s : scope.Scopes) (id : graph.Instance) (n : graph.Name) :
    Tracks s origin → Returns (fun p => Tracks p.2 origin) (scope.Scopes.exclude s id n) := by
  intro h out call
  exact (UpdateTrace.excluded s s id n (.refl s) out call).tracks h

theorem promoted (origin : scope.Scopes) (s : scope.Scopes) (id : graph.Instance) (v : scope.Binding) :
    Tracks s origin → Returns (fun t => Tracks t origin) (scope.Scopes.promote s id v) := by
  intro h out call
  exact (UpdateTrace.promoted s s id v (.refl s) out call).tracks h

theorem each_input (origin : scope.Scopes) (g : graph.Graph) (id : graph.Instance) :
    ∀ it s, Tracks s origin → Returns (fun t => Tracks t origin)
      («structure».inputs.Facts.publish_inputs_loop it g s id) := by
  intro it s h out call
  exact (UpdateTrace.each_input s g id it s (.refl s) out call).tracks h

theorem published (origin : scope.Scopes) (f : «structure».Facts) (g : graph.Graph)
    (s : scope.Scopes) (id : graph.Instance) :
    Tracks s origin → Returns (fun t => Tracks t origin)
      («structure».inputs.Facts.publish_inputs f g s id) := by
  intro h out call
  exact (UpdateTrace.published s f g s id (.refl s) out call).tracks h

theorem votes (origin : scope.Scopes) (id : graph.Instance) :
    ∀ it s c, Tracks s origin → Returns (fun t => Tracks t.1 origin)
      («structure».inputs.Facts.detect_loop it s id c) := by
  intro it s c h out call
  exact (UpdateTrace.votes s id it s c (.refl s) out call).tracks h

theorem detected (origin : scope.Scopes) (f : «structure».Facts) (g : graph.Graph)
    (s : scope.Scopes) (id : graph.Instance) (c : «structure».solve.Changes) :
    Tracks s origin → Returns (fun t => Tracks t.2.1 origin)
      («structure».inputs.Facts.detect f g s id c) := by
  intro h out call
  exact (UpdateTrace.detected s f g s id c (.refl s) out call).tracks h

end Trace

theorem excluded (root : graph.Instance) (s : scope.Scopes) (id : graph.Instance) (n : graph.Name) :
    RootIndex s root → Returns (fun p => RootIndex p.2 root) (scope.Scopes.exclude s id n) := by
  intro h out call
  exact (Trace.excluded s s id n (.refl s) out call).atRoot h

theorem promoted (root : graph.Instance) (s : scope.Scopes) (id : graph.Instance) (v : scope.Binding) :
    RootIndex s root → Returns (fun t => RootIndex t root) (scope.Scopes.promote s id v) := by
  intro h out call
  exact (Trace.promoted s s id v (.refl s) out call).atRoot h

theorem each_input (root : graph.Instance) (g : graph.Graph) (id : graph.Instance) :
    ∀ it s, RootIndex s root → Returns (fun t => RootIndex t root)
      («structure».inputs.Facts.publish_inputs_loop it g s id) := by
  intro it s h out call
  exact (Trace.each_input s g id it s (.refl s) out call).atRoot h

theorem published (root : graph.Instance) (f : «structure».Facts) (g : graph.Graph)
    (s : scope.Scopes) (id : graph.Instance) :
    RootIndex s root → Returns (fun t => RootIndex t root)
      («structure».inputs.Facts.publish_inputs f g s id) := by
  intro h out call
  exact (Trace.published s f g s id (.refl s) out call).atRoot h

theorem votes (root : graph.Instance) (id : graph.Instance) :
    ∀ it s c, RootIndex s root → Returns (fun t => RootIndex t.1 root)
      («structure».inputs.Facts.detect_loop it s id c) := by
  intro it s c h out call
  exact (Trace.votes s id it s c (.refl s) out call).atRoot h

theorem detected (root : graph.Instance) (f : «structure».Facts) (g : graph.Graph)
    (s : scope.Scopes) (id : graph.Instance) (c : «structure».solve.Changes) :
    RootIndex s root → Returns (fun t => RootIndex t.2.1 root)
      («structure».inputs.Facts.detect f g s id c) := by
  intro h out call
  exact (Trace.detected s f g s id c (.refl s) out call).atRoot h

end RustM4.Ownership.Settlement
