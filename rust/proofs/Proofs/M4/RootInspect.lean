import Proofs.M4.RootDeferred
import Proofs.M4.RootEnlist

/-! The three inspection loops preserve the ownership tables, including
the exact lookup sites and the ingress of the root. -/

namespace RustM4.Ownership.Deferred

open Aeneas.Std katlang_kernel scope.deferred Access.Root

abbrev Fields (last : Type) :=
  alloc.vec.Vec scope.Level × alloc.vec.Vec graph.Instance × Usize × Usize ×
  alloc.vec.Vec graph.Instance × alloc.vec.Vec Bool ×
  alloc.vec.Vec (Option scope.Occurrence) × scope.Index graph.Member ×
  scope.Index scope.Binding × scope.Index scope.Binding × scope.Index Unit ×
  alloc.vec.Vec Bool × last

def before {α : Type} : Fields (alloc.vec.Vec Bool × α) → scope.Scopes
  | (a,b,c,u,e,f,j,l,m,n,o,p,q,_) => ⟨a,b,c,u,e,f,j,l,m,n,o,p,q⟩

def after : Fields (alloc.vec.Vec Bool) → scope.Scopes
  | (a,b,c,u,e,f,j,l,m,n,o,p,q) => ⟨a,b,c,u,e,f,j,l,m,n,o,p,q⟩

namespace Tables

variable (prior : scope.Scopes) (g : graph.Graph) (d : graph.Name)

theorem each_site (id : graph.Instance) :
    ∀ s c j, Preserved prior s → Returns (fun p => Preserved prior p.1)
      (scope.deferred.Scopes.inspect_loop0_loop0 s g d c id j) := by
  apply scope.deferred.Scopes.inspect_loop0_loop0.fixpoint_induct g d id
    (motive := fun loop => ∀ s c j, Preserved prior s →
      Returns (fun p => Preserved prior p.1) (loop s c j))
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

private theorem each_level :
    ∀ s c i, Preserved prior s → Returns (fun p => Preserved prior (before p))
      (scope.deferred.Scopes.inspect_loop0 s g d c i) := by
  apply scope.deferred.Scopes.inspect_loop0.fixpoint_induct g d
    (motive := fun loop => ∀ s c i, Preserved prior s →
      Returns (fun p => Preserved prior (before p)) (loop s c i))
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
        exact ih t c'' k (each_site prior g d id s c' _ h _ sites) _ run
      · obtain ⟨k,_,run⟩ := returned run
        exact ih s c k h _ run

theorem work :
    ∀ s c, Preserved prior s → Returns (fun t => Preserved prior t)
      (scope.deferred.Scopes.inspect_loop1 s g c) := by
  apply scope.deferred.Scopes.inspect_loop1.fixpoint_induct g
    (motive := fun loop => ∀ s c, Preserved prior s →
      Returns (fun t => Preserved prior t) (loop s c))
  · frame_admissible
  · intro loop ih s c h out run
    dsimp only at run
    obtain ⟨⟨o,w⟩,_,run⟩ := returned run
    rcases o with _|(id|n)
    · cases Result.ok_injective run; exact h
    · obtain ⟨⟨c',t⟩,step,run⟩ := returned run
      exact ih t c' (body { c with work := w } g id h _ step) _ run
    · obtain ⟨⟨c',t⟩,step,run⟩ := returned run
      exact ih t c' (expression { c with work := w } n h _ step) _ run

private theorem fixed_lists :
    ∀ s j, Preserved prior s → Returns (fun p => Preserved prior (after p))
      (scope.deferred.Scopes.inspect_loop2 s g j) := by
  apply scope.deferred.Scopes.inspect_loop2.fixpoint_induct g
    (motive := fun loop => ∀ s j, Preserved prior s →
      Returns (fun p => Preserved prior (after p)) (loop s j))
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

theorem inspect {s : scope.Scopes} (h : Preserved prior s) :
    Returns (fun t => Preserved prior t) (scope.deferred.Scopes.inspect s g d) := by
  intro t run
  unfold scope.deferred.Scopes.inspect at run
  obtain ⟨c,_,run⟩ := returned run
  obtain ⟨x,scanned,run⟩ := returned run
  have starts := each_level prior g d s c _ h x scanned
  obtain ⟨a,b,c₁,u,e,f,j,l,m,n,o,p,q,c'⟩ := x
  obtain ⟨t',processed,run⟩ := returned run
  have picked := work prior g _ c' starts t' processed
  obtain ⟨y,fixed,run⟩ := returned run
  have finish := fixed_lists prior g t' _ picked y fixed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := y
  cases Result.ok_injective run
  exact finish

end Tables

variable (root : graph.Instance) (g : graph.Graph) (d : graph.Name)

theorem each_site (id : graph.Instance) :
    ∀ s c j, RootIndex s root → Returns (fun p => RootIndex p.1 root)
      (scope.deferred.Scopes.inspect_loop0_loop0 s g d c id j) :=
  fun s c j h p call => Preserved.root (Tables.each_site s g d id s c j (.refl s) p call) h

theorem work :
    ∀ s c, RootIndex s root → Returns (fun t => RootIndex t root)
      (scope.deferred.Scopes.inspect_loop1 s g c) :=
  fun s c h t call => (Tables.work s g s c (.refl s) t call).root h

theorem preserves {s : scope.Scopes} (h : RootIndex s root) :
    Returns (fun t => RootIndex t root) (scope.deferred.Scopes.inspect s g d) :=
  fun t call => (Tables.inspect s g d (.refl s) t call).root h

end RustM4.Ownership.Deferred
