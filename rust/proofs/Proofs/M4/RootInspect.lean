import Proofs.M4.RootDeferred
import Proofs.M4.RootEnlist

/-! Inspecting a clause can mark sites, graphs and level flags. None
of those edits may replace the root's ingress or reorder the visits. -/

namespace RustM4.Ownership.Deferred

open Aeneas.Std katlang_kernel scope.deferred Access.Root

variable (root : graph.Instance) (g : graph.Graph) (d : graph.Name)

theorem each_site (id : graph.Instance) :
    ∀ s c j, RootIndex s root → Returns (fun p => RootIndex p.1 root)
      (scope.deferred.Scopes.inspect_loop0_loop0 s g d c id j) := by
  apply scope.deferred.Scopes.inspect_loop0_loop0.fixpoint_induct g d id
    (motive := fun loop => ∀ s c j, RootIndex s root →
      Returns (fun p => RootIndex p.1 root) (loop s c j))
  · frame_admissible
  · intro loop ih s c j h out run
    dsimp only at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some n =>
      obtain ⟨⟨c',t⟩,seed,run⟩ := returned run
      obtain ⟨k,_,run⟩ := returned run
      exact ih t c' k (seeded c g n d h _ seed) _ run

abbrev Fields (last : Type) :=
  alloc.vec.Vec scope.Level × alloc.vec.Vec graph.Instance × Usize × Usize ×
  alloc.vec.Vec graph.Instance × alloc.vec.Vec Bool ×
  alloc.vec.Vec (Option scope.Occurrence) × scope.Index graph.Member ×
  scope.Index scope.Binding × scope.Index scope.Binding × scope.Index Unit × last

def before {α : Type} : Fields (alloc.vec.Vec Bool × α) → scope.Scopes
  | (a,b,c,u,e,f,j,l,m,n,o,p,_) => ⟨a,b,c,u,e,f,j,l,m,n,o,p⟩

def after : Fields (alloc.vec.Vec Bool) → scope.Scopes
  | (a,b,c,u,e,f,j,l,m,n,o,p) => ⟨a,b,c,u,e,f,j,l,m,n,o,p⟩

private theorem each_level :
    ∀ s c i, RootIndex s root → Returns (fun p => RootIndex (before p) root)
      (scope.deferred.Scopes.inspect_loop0 s g d c i) := by
  apply scope.deferred.Scopes.inspect_loop0.fixpoint_induct g d
    (motive := fun loop => ∀ s c i, RootIndex s root →
      Returns (fun p => RootIndex (before p) root) (loop s c i))
  · frame_admissible
  · intro loop ih s c i h out run
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨l,_,run⟩ := returned run
      split at run
      · obtain ⟨c',_,run⟩ := returned run
        obtain ⟨⟨t,c''⟩,sites,run⟩ := returned run
        obtain ⟨k,_,run⟩ := returned run
        exact ih t c'' k (each_site root g d id s c' _ h _ sites) _ run
      · obtain ⟨k,_,run⟩ := returned run
        exact ih s c k h _ run

theorem work :
    ∀ s c, RootIndex s root → Returns (fun t => RootIndex t root)
      (scope.deferred.Scopes.inspect_loop1 s g c) := by
  apply scope.deferred.Scopes.inspect_loop1.fixpoint_induct g
    (motive := fun loop => ∀ s c, RootIndex s root →
      Returns (fun t => RootIndex t root) (loop s c))
  · frame_admissible
  · intro loop ih s c h out run
    dsimp only at run
    obtain ⟨⟨o,w⟩,_,run⟩ := returned run
    rcases o with _|(id|n)
    · cases Result.ok_injective run; exact h
    · obtain ⟨⟨c',t⟩,step,run⟩ := returned run
      exact ih t c' (Deferred.body { c with work := w } g id h _ step) _ run
    · obtain ⟨⟨c',t⟩,step,run⟩ := returned run
      exact ih t c' (Deferred.expression { c with work := w } n h _ step) _ run

private theorem fixed_lists :
    ∀ s j, RootIndex s root → Returns (fun p => RootIndex (after p) root)
      (scope.deferred.Scopes.inspect_loop2 s g j) := by
  apply scope.deferred.Scopes.inspect_loop2.fixpoint_induct g
    (motive := fun loop => ∀ s j, RootIndex s root →
      Returns (fun p => RootIndex (after p) root) (loop s j))
  · frame_admissible
  · intro loop ih s j h out run
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨l,_,run⟩ := returned run
      obtain ⟨t,put,run⟩ := returned run
      obtain ⟨k,_,run⟩ := returned run
      refine ih t k ?_ _ run
      split at put
      · obtain ⟨fixed,_,put⟩ := returned put
        obtain ⟨⟨v,back⟩,atId,put⟩ := returned put
        cases Result.ok_injective put
        exact h.edit atId { v with fixed_list := fixed } rfl
      · cases Result.ok_injective put; exact h

theorem preserves {s : scope.Scopes} (h : RootIndex s root) :
    Returns (fun t => RootIndex t root) (scope.deferred.Scopes.inspect s g d) := by
  intro t run
  unfold scope.deferred.Scopes.inspect at run
  obtain ⟨c,_,run⟩ := returned run
  obtain ⟨x,scanned,run⟩ := returned run
  have starts := each_level root g d s c _ h x scanned
  obtain ⟨a,b,c₁,u,e,f,j,l,m,n,o,p,c'⟩ := x
  obtain ⟨t',processed,run⟩ := returned run
  have picked := work root g _ c' starts t' processed
  obtain ⟨y,fixed,run⟩ := returned run
  have finish := fixed_lists root g t' _ picked y fixed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩ := y
  cases Result.ok_injective run
  exact finish

end RustM4.Ownership.Deferred
