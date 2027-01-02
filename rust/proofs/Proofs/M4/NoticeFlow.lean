import Proofs.M4.NoticeFrame

/-! Follow the forwarding index inside returned tuples. The projection
keeps the entire cache as well as faults and omission ordinals. -/

namespace RustM4.Reporting.Forward.Flow

open Aeneas.Std katlang_kernel Access.Root

class Output (α : Type) where
  changes : α → rewrite.Rewrites

instance : Output rewrite.Rewrites := ⟨id⟩
instance {β : Type} : Output (rewrite.Rewrites × β) := ⟨Prod.fst⟩
instance (priority := low) {α β : Type} [Output β] : Output (α × β) :=
  ⟨fun p => Output.changes p.2⟩

abbrev Preserves (s : scope.Scopes) {α} [Output α] (m : Result α) :=
  Returns (fun p => Backed s (Output.changes p)) m

variable {α β : Type} {s : scope.Scopes}

theorem ignoreResult [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Preserves s (k a)) : Preserves s (Aeneas.Std.bind m k) := by
  intro b get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a b step

theorem sequence [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Preserves s m) (tail : ∀ a, Backed s (Output.changes a) → Preserves s (k a)) :
    Preserves s (Aeneas.Std.bind m k) := by
  intro b get
  obtain ⟨a,call,step⟩ := returned get
  exact tail a (first a call) b step

theorem finish [Output α] (a : α) (same : Backed s (Output.changes a)) :
    Preserves s (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact same

theorem family [Output β] {r : rewrite.Rewrites} {o n target why lone}
    {k : Issues → Result β} (prior : Backed s r)
    (tail : ∀ issues, Backed s {r with issues := issues} → Preserves s (k issues)) :
    Preserves s (Aeneas.Std.bind
      (alloc.vec.Vec.push r.issues ⟨o,.Family n target why lone⟩) k) := by
  intro b get
  obtain ⟨a,call,step⟩ := returned get
  exact tail a ⟨prior.1.family call,prior.2⟩ b step

scoped macro "flow_step" : tactic => `(tactic|
  first
  | (apply Flow.finish; assumption)
  | (apply Flow.family; assumption; intro; intro)
  | (apply Flow.sequence; rotate_left; port_arg; intro)
  | (apply Flow.ignoreResult; port_arg)
  | split
  | simp only [Pass.pair,Function.uncurry])

theorem installLoop (arena owner) : ∀ self meter cursor, Backed s self →
    Preserves s (rewrite.Rewrites.install_loop arena self owner meter cursor) := by
  apply rewrite.Rewrites.install_loop.fixpoint_induct arena owner
    (motive := fun loop => ∀ self meter cursor, Backed s self → Preserves s (loop self meter cursor))
  · frame_admissible
  intro loop ih self meter cursor prior
  dsimp only
  repeat' first | (apply ih; assumption) | flow_step

theorem install (self g choices id meter) (prior : Backed s self) :
    Preserves s (rewrite.Rewrites.install self g choices id meter) := by
  unfold rewrite.Rewrites.install
  repeat' first | (apply installLoop; assumption) | flow_step

theorem register (self key rows) (prior : Backed s self) :
    Preserves s (rewrite.Rewrites.register self key rows) := by
  unfold rewrite.Rewrites.register
  repeat' flow_step

end RustM4.Reporting.Forward.Flow
