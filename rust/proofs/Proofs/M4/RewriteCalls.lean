import Proofs.M4.RewriteFrame

/-! Composition for the pattern and written-body frame. The graph
projection is shared with the placement proof. -/

namespace RustM4.Access.Placement.Keep

open Aeneas.Std katlang_kernel Root
open Pass (Output)

variable {g : graph.Graph} {α β : Type}

abbrev Keeps (g : graph.Graph) {α : Type} [Output α] (r : Result α) :=
  Returns (fun p => Frame g (Output.arena p)) r

theorem stable [Output α] {m : Result α} (proof : Keeps g m) : Pass.Preserves g m :=
  fun x run => (proof x run).toStable

theorem ignoreResult [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Keeps g (k a)) : Keeps g (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a v step

theorem sequence [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Keeps g m) (tail : ∀ a, Keeps (Output.arena a) (k a)) :
    Keeps g (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,call,step⟩ := returned get
  exact (first a call).trans (tail a v step)

theorem editing [Output β] {i} {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (tail : ∀ a back, (∀ x, retained x = retained a → (x.kind = .Written → a.kind = .Written) → Frame g (back x)) → Keeps g (k (a,back))) :
    Keeps g (Aeneas.Std.bind (graph.Graph.edit g i) k) := by
  intro v get
  obtain ⟨⟨a,b⟩,call,step⟩ := returned get
  exact tail a b (Frame.edit call) v step

theorem continuing [Output β] {i h} {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (prior : Frame g h)
    (tail : ∀ a back, (∀ x, retained x = retained a → (x.kind = .Written → a.kind = .Written) → Frame g (back x)) → Keeps g (k (a,back))) :
    Keeps g (Aeneas.Std.bind (graph.Graph.edit h i) k) := by
  intro v get
  obtain ⟨⟨a,b⟩,call,step⟩ := returned get
  exact tail a b (fun x eq kind => prior.trans (Frame.edit call x eq kind)) v step

theorem finish [Output α] (a : α) (same : Frame g (Output.arena a)) :
    Keeps g (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact same

scoped macro "keep_step" : tactic => `(tactic|
  first
  | (apply Keep.finish; exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,fun _ x => x⟩)
  | (apply Keep.finish; apply_assumption; rfl; first | exact id | (intro bad; contradiction))
  | (apply Keep.editing; intro; intro; intro)
  | (apply Keep.continuing; (apply_assumption; rfl; first | exact id | (intro bad; contradiction)); intro; intro; intro)
  | (apply Keep.sequence; rotate_left; port_arg)
  | (apply Keep.ignoreResult; port_arg)
  | split
  | simp only [Pass.uncurryPair,Function.uncurry])

theorem rows (g : graph.Graph) (xs : alloc.vec.Vec graph.Node) :
    Keeps g (graph.Graph.bundle g xs) := by
  unfold graph.Graph.bundle
  repeat' keep_step

theorem node (g : graph.Graph) (term : graph.Term) (site : Option graph.Site) :
    Keeps g (graph.Graph.expression g term site) := by
  unfold graph.Graph.expression
  repeat' keep_step

end RustM4.Access.Placement.Keep
