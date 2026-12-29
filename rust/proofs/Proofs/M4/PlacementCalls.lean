import Proofs.M4.PlacementFrame

/-! Composition rules for the graph returned inside an extracted tuple.
To skip a call the continuation has to work for *every* value that could
flow from it. The rule for a graph edit keeps the old fields only where
the continuation proves that the edited record retained them. -/

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel Root

class Output (α : Type) where
  arena : α → graph.Graph

instance : Output graph.Graph := ⟨id⟩
instance {β : Type} : Output (graph.Graph × β) := ⟨Prod.fst⟩
instance (priority := low) {α β : Type} [Output β] : Output (α × β) :=
  ⟨fun p => Output.arena p.2⟩

variable {g : graph.Graph} {α β : Type}

abbrev Preserves (g : graph.Graph) {α : Type} [Output α] (r : Result α) :=
  Returns (fun p => Stable g (Output.arena p)) r

theorem ignoreResult [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Preserves g (k a)) : Preserves g (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a v step

theorem sequence [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Preserves g m) (tail : ∀ a, Preserves (Output.arena a) (k a)) :
    Preserves g (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,call,step⟩ := returned get
  exact (first a call).trans (tail a v step)

theorem editing [Output β] {i} {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (tail : ∀ a back, (∀ x, retained x = retained a → Stable g (back x)) → Preserves g (k (a,back))) :
    Preserves g (Aeneas.Std.bind (graph.Graph.edit g i) k) := by
  intro v get
  obtain ⟨⟨a,b⟩,call,step⟩ := returned get
  exact tail a b (Stable.edit call) v step

theorem continuing [Output β] {i h} {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (prior : Stable g h)
    (tail : ∀ a back, (∀ x, retained x = retained a → Stable g (back x)) → Preserves g (k (a,back))) :
    Preserves g (Aeneas.Std.bind (graph.Graph.edit h i) k) := by
  intro v get
  obtain ⟨⟨a,b⟩,call,step⟩ := returned get
  exact tail a b (fun x eq => prior.trans (Stable.edit call x eq)) v step

theorem uncurryPair {γ : Type} (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by cases p; rfl

theorem finish [Output α] (a : α) (same : Stable g (Output.arena a)) :
    Preserves g (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact same

scoped macro "pass_step" : tactic => `(tactic|
  first
  | (apply Pass.finish; exact ⟨rfl,rfl,rfl,rfl⟩)
  | (apply Pass.finish; apply_assumption; rfl)
  | (apply Pass.editing; intro; intro; intro)
  | (apply Pass.continuing; (apply_assumption; rfl); intro; intro; intro)
  | (apply Pass.sequence; rotate_left; port_arg)
  | (apply Pass.ignoreResult; port_arg)
  | split
  | simp only [Pass.uncurryPair,Function.uncurry])

theorem patternVector (g : graph.Graph) (xs : alloc.vec.Vec graph.Pattern) :
    Preserves g (graph.Graph.signature g xs) := by
  unfold graph.Graph.signature
  repeat' pass_step

theorem rows (g : graph.Graph) (xs : alloc.vec.Vec graph.Node) :
    Preserves g (graph.Graph.bundle g xs) := by
  unfold graph.Graph.bundle
  repeat' pass_step

theorem node (g : graph.Graph) (term : graph.Term) (site : Option graph.Site) :
    Preserves g (graph.Graph.expression g term site) := by
  unfold graph.Graph.expression
  repeat' pass_step

end RustM4.Access.Placement.Pass
