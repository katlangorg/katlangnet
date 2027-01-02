import Proofs.M4.SourceEntering

/-! The length of `unused` is separate from the information about ownership
and lookup preserved by inspection. Follow the same loops as RootDeferred
and RootInspect, measuring just this vector. Only mark_used writes it,
and a checked slice update preserves its length. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership Access.Root
open Ownership.Deferred (observe final combine before after site_bound reserve reserved)
open scope.deferred

variable {α β : Type} {s t : scope.Scopes} {prior : Nat}

private def Count (n : Nat) (s : scope.Scopes) : Prop := s.unused.val.length = n

private theorem marked (h : Count prior s) (region : Usize) :
    Returns (Count prior) (scope.deferred.Scopes.mark_used s region) := by
  intro t run
  let k := core.num.Usize.saturating_sub region 1#usize
  have get : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Bool) s.unused.slice k =
      .ok (s.unused.val[k.val]?,s.unused.slice.set_opt k) := RustM3.update _ _
  dsimp only [k] at get
  simp only [Scopes.mark_used,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get] at run
  split at run <;> cases Result.ok_injective run <;>
    change (s.unused.slice.set_opt _ _).val.length = prior <;>
    rw [Slice.set_opt_val_eq,List.length_set_opt] <;> exact h

private theorem Count.edit {id : graph.Instance} {l : scope.Level} {back : scope.Level → scope.Scopes}
    (h : Count prior s) (run : scope.Scopes.edit s id = .ok (l,back))
    (v : scope.Level) : Count prior (back v) := by
  cases atId : s.levels.val[id.val]? with
  | none =>
    have get : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice id =
        .ok (s.levels.val[id.val]?,s.levels.slice.set_opt id) := RustM3.update _ _
    simp [scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,get,atId] at run
  | some a =>
    cases Result.ok_injective (run.symm.trans (Ownership.edit atId))
    exact h

private theorem updated {P : β → Prop} {id : graph.Instance}
    {next : scope.Level × (scope.Level → scope.Scopes) → Result β}
    (h : Count prior s)
    (doNext : ∀ (l : scope.Level) (back : scope.Level → scope.Scopes),
      (∀ v : scope.Level, Count prior (back v)) →
      Returns P (next (l,back))) :
    Returns P (Aeneas.Std.bind (scope.Scopes.edit s id) next) := by
  intro b ok
  obtain ⟨⟨l,back⟩,hit,more⟩ := returned ok
  exact doNext l back (h.edit hit) b more

private def kept (prior : Nat) (a : Clause × scope.Scopes) := Count prior a.2

private theorem forwarded (c : Clause) (r : Usize) (n : graph.Name) (h : Count prior s) :
    Returns (kept prior) (Clause.forward c s r n) := by
  unfold Clause.forward
  repeat' first
    | (refine final ?_; exact h)
    | (refine combine (marked h r) ?_; intro t current; refine observe ?_; intro; refine observe ?_; intro;
        refine final ?_; exact current)
    | (refine observe ?_; port_arg)
    | split
    | simp only [uncurry_apply_pair]

private theorem clause_step {P : β → Prop} {call : Result (Clause × scope.Scopes)}
    {next : Clause × scope.Scopes → Result β} (id : Nat)
    (hit : Returns (kept id) call)
    (tail : ∀ c t, Count id t → Returns P (next (c,t))) :
    Returns P (Aeneas.Std.bind call next) := by
  refine combine hit ?_
  rintro ⟨c,t⟩ h
  exact tail c t h

private theorem seeded (c : Clause) (g : graph.Graph) (n : graph.Node) (d : graph.Name)
    (h : Count prior s) : Returns (kept prior) (Clause.seed c g s n d) := by
  unfold Clause.seed
  refine observe ?_
  rintro (_|site)
  · refine final ?_; exact h
  refine observe ?_
  intro l
  refine observe ?_
  intro o
  refine clause_step prior ?_ ?_
  · split
    · refine observe ?_
      intro direct
      refine combine (Q := fun t => Count prior t) ?_ ?_
      · split
        · exact final h
        · exact marked h _
      · intro t current
        refine observe ?_
        intro
        refine final ?_
        exact current
    · refine final ?_; exact h
  · intro c1 t current
    refine observe ?_
    intro e
    cases e.term <;> repeat' first
      | (refine final ?_; exact current)
      | (refine observe ?_; port_arg)

private theorem body (c : Clause) (g : graph.Graph) (id : graph.Instance) (h : Count prior s) :
    Returns (kept prior) (Clause.body c g s id) := by
  unfold Clause.body
  refine observe ?_
  intro l
  split
  · refine final ?_; exact h
  split
  · refine final ?_; exact h
  refine updated h ?_
  intro a back keep
  have current := keep { a with reaches := true }
  refine observe ?_
  intro b
  repeat' first
    | (refine final ?_; exact current)
    | (refine clause_step prior (forwarded _ _ _ current) ?_; intro _ _ ok; refine observe ?_; intro;
        refine final ?_; exact ok)
    | (refine observe ?_; port_arg)
    | split

private theorem expression (c : Clause) (n : graph.Node) (h : Count prior s) :
    Returns (kept prior) (Clause.expression c s n) := by
  unfold Clause.expression
  refine combine (Q := fun o => scope.Scopes.site s n = .ok o) (fun _ read => read) ?_
  rintro (_|site) read
  · refine final ?_; exact h
  obtain ⟨v,loop,bound,_⟩ := reserve (site_bound read) rfl
  have get : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Bool) v.slice n =
      .ok (v.val[n.val]?,v.slice.set_opt n) := RustM3.update _ _
  have found := List.getElem?_eq_getElem bound
  simp only [loop,reserved,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,found]
  split
  · refine final ?_; exact h
  cases site.parent with
  | some p =>
    refine observe ?_
    intro
    refine final ?_; exact h
  | none =>
    refine observe ?_
    intro pos
    refine combine (Q := fun t => Count prior t) ?_ ?_
    · split
      · refine updated (h) ?_
        intro l put edit
        refine final ?_
        exact edit _
      · refine final ?_; exact h
    · intro t current
      refine observe ?_
      intro src
      refine clause_step prior ?_ ?_
      · cases src
        · refine final ?_; exact current
        · refine observe ?_
          intro
          exact forwarded _ _ _ current
      · intro _ _ ok
        refine observe ?_
        intro
        refine final ?_; exact ok

variable (prior : Nat) (g : graph.Graph) (d : graph.Name)

private theorem each_site (id : graph.Instance) :
    ∀ s c j, Count prior s → Returns (fun p => Count prior p.1)
      (scope.deferred.Scopes.inspect_loop0_loop0 s g d c id j) := by
  apply scope.deferred.Scopes.inspect_loop0_loop0.fixpoint_induct g d id
    (motive := fun loop => ∀ s c j, Count prior s →
      Returns (fun p => Count prior p.1) (loop s c j))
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
    ∀ s c i, Count prior s → Returns (fun p => Count prior (before p))
      (scope.deferred.Scopes.inspect_loop0 s g d c i) := by
  apply scope.deferred.Scopes.inspect_loop0.fixpoint_induct g d
    (motive := fun loop => ∀ s c i, Count prior s →
      Returns (fun p => Count prior (before p)) (loop s c i))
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

private theorem work :
    ∀ s c, Count prior s → Returns (fun t => Count prior t)
      (scope.deferred.Scopes.inspect_loop1 s g c) := by
  apply scope.deferred.Scopes.inspect_loop1.fixpoint_induct g
    (motive := fun loop => ∀ s c, Count prior s →
      Returns (fun t => Count prior t) (loop s c))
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
    ∀ s j, Count prior s → Returns (fun p => Count prior (after p))
      (scope.deferred.Scopes.inspect_loop2 s g j) := by
  apply scope.deferred.Scopes.inspect_loop2.fixpoint_induct g
    (motive := fun loop => ∀ s j, Count prior s →
      Returns (fun p => Count prior (after p)) (loop s j))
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
        exact h.edit atId { v with fixed_list := fixed }
      · cases Result.ok_injective put; exact h

private theorem inspect {s : scope.Scopes} (h : Count prior s) :
    Returns (fun t => Count prior t) (scope.deferred.Scopes.inspect s g d) := by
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

theorem inspected_count {g : graph.Graph} {p : prelude.Prelude}
    (run : inspected s g p = .ok t) : t.unused.val.length = s.unused.val.length := by
  unfold inspected at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; rfl
  obtain ⟨_,_,run⟩ := returned run
  exact inspect _ _ _ (s := s) rfl _ run

end RustM4.Configured.SourceClauseArrival
