import Proofs.M4.SourceKeepingStates

/-! The loops of the metered rewrite. A property that every single step keeps holds at the end. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open SourceScheduledSettlement (finishes iter_runs)

/-- The steps of a metered rewrite keep the property `I`. The occurrences that it rewrites lie in
`K`. -/
structure Carries (K : graph.Node → Prop) (sc : scope.Scopes) (f : «structure».Facts)
    (s : signature.Selection)
    (I : rewrite.Rewrites → graph.Graph → overlay.Map → budget.Meter → Prop) : Prop where
  occurrence : ∀ {e g m i n x e' h u y}, I e g m x → K n →
    katlang_kernel.rewrite.Rewrites.occurrence e g m sc s (i,n) x = .ok (e',h,u,y) → I e' h u y
  stopped : ∀ {e g m x} o, I e g m x → I {e with stopped := o} g m x
  spend : ∀ {e g m x b y}, I e g m x → budget.Meter.spend x 1#usize = .ok (b,y) → I e g m y
  install : ∀ {e g m i x e' h y}, I e g m x →
    katlang_kernel.rewrite.Rewrites.install e g s i x = .ok (e',h,y) → I e' h m y
  publish : ∀ {e g m i x h}, I e g m x → overlay.Map.publish m g i = .ok h → I e h m x
  turn : ∀ {e g m i x h}, I e g m x → rewrite.alias g m f s i = .ok h → I e h m x

variable {K : graph.Node → Prop} {sc : scope.Scopes} {f : «structure».Facts} {s : signature.Selection}
  {I : rewrite.Rewrites → graph.Graph → overlay.Map → budget.Meter → Prop}
  {e e' : rewrite.Rewrites} {g h : graph.Graph} {m u : overlay.Map} {x y : budget.Meter}
  {id : graph.Instance}

private theorem holders0 (C : Carries K sc f s I) : ∀ (zs : List scope.Row)
    (it : core.slice.iter.Iter scope.Row) (g : graph.Graph) (prev : graph.Instance) h, Rest it zs →
      I e g m x → rewrite.Rewrites.body_loop0 it g m id prev = .ok h → I e h m x := by
  intro zs
  induction zs with
  | nil =>
    intro it g prev h pending state run
    rw [rewrite.Rewrites.body_loop0.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact state
  | cons z zs ih =>
    intro it g prev h pending state run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [rewrite.Rewrites.body_loop0.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    split at run
    · split at run
      · obtain ⟨g1,put,run⟩ := returned run
        exact ih _ _ _ _ later (C.publish state put) run
      · exact ih _ _ _ _ later state run
    · exact ih _ _ _ _ later state run

private theorem holders2 (C : Carries K sc f s I) : ∀ (zs : List scope.Row)
    (it : core.slice.iter.Iter scope.Row) (g : graph.Graph) (prev : graph.Instance) h, Rest it zs →
      I e g m x → rewrite.Rewrites.body_loop2 it g m id prev = .ok h → I e h m x := by
  intro zs
  induction zs with
  | nil =>
    intro it g prev h pending state run
    rw [rewrite.Rewrites.body_loop2.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact state
  | cons z zs ih =>
    intro it g prev h pending state run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [rewrite.Rewrites.body_loop2.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    split at run
    · split at run
      · obtain ⟨g1,put,run⟩ := returned run
        exact ih _ _ _ _ later (C.publish state put) run
      · exact ih _ _ _ _ later state run
    · exact ih _ _ _ _ later state run

private theorem occurrences (C : Carries K sc f s I) (order : alloc.vec.Vec graph.Node)
    (kept : ∀ n ∈ order.val, K n) : ∀ (o : Nat) (j : Usize) (e : rewrite.Rewrites) (g : graph.Graph)
      (m : overlay.Map) (x : budget.Meter) q, j.val = o → I e g m x →
      katlang_kernel.rewrite.Rewrites.body_loop1 e g m sc s.finished s.system.units s.system.equations
        s.system.earlier s.system.uses s.system.signatures s.system.conflicts s.system.order
        s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges
        s.rounds s.classifications s.interrupted id x.work x.reads x.entries x.storage
        x.max_work x.max_reads x.max_entries x.max_storage x.failure x.cancel_at order j = .ok q →
      I q.1 q.2.1 q.2.2.1 ⟨q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2.1,q.2.2.2.2.2.2.1,q.2.2.2.2.2.2.2.1,
        q.2.2.2.2.2.2.2.2.1,q.2.2.2.2.2.2.2.2.2.1,q.2.2.2.2.2.2.2.2.2.2.1,
        q.2.2.2.2.2.2.2.2.2.2.2.1,q.2.2.2.2.2.2.2.2.2.2.2.2⟩ := by
  intro o
  induction o with
  | zero =>
    intro j e g m x q zero state run
    rw [katlang_kernel.rewrite.Rewrites.body_loop1.eq_def,ite_eq_right (by scalar_tac)] at run
    cases Result.ok_injective run
    exact state
  | succ o ih =>
    intro j e g m x q count state run
    rw [katlang_kernel.rewrite.Rewrites.body_loop1.eq_def,ite_eq_left (by scalar_tac)] at run
    dsimp only at run
    split at run
    swap
    · cases Result.ok_injective run
      exact state
    have before : (core.num.Usize.saturating_sub j 1#usize).val = o := by
      rw [RustM3.sub_val]
      simp [count]
    simp only [lift,bind_ok,fetch,deref_val] at run
    cases read : order.val[(core.num.Usize.saturating_sub j 1#usize).val]? with
    | none =>
      rw [read] at run
      exact ih _ _ _ _ x _ before state run
    | some n =>
      rw [read] at run
      dsimp only at run
      obtain ⟨⟨e1,g1,m1,x1⟩,step,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      have next := C.occurrence state (kept n (List.mem_of_getElem? read)) step
      split at run
      · exact ih _ _ _ _ x1 _ before (C.stopped _ next) run
      · exact ih _ _ _ _ x1 _ before next run

private theorem bodies (C : Carries K sc f s I)
    (kept : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, K n) (state : I e g m x)
    (run : katlang_kernel.rewrite.Rewrites.body e g m sc s id x = .ok (e',h,u,y)) : I e' h u y := by
  unfold katlang_kernel.rewrite.Rewrites.body at run
  obtain ⟨⟨e1,g1,x1⟩,install,run⟩ := returned run
  have one := C.install state install
  simp only [uncurry_apply_pair,fetch,deref_val,bind_ok] at run
  split at run
  · obtain ⟨l,_,run⟩ := returned run
    obtain ⟨it,start,run⟩ := returned run
    obtain ⟨it',again,pending⟩ := finishes (iter_runs l.written)
    cases Result.ok_injective (again.symm.trans start)
    obtain ⟨g2,loop,run⟩ := returned run
    obtain ⟨g3,put,run⟩ := returned run
    cases Result.ok_injective run
    exact C.publish (holders0 C _ _ _ _ _ pending one loop) put
  · rename_i order read
    obtain ⟨e2,stop,run⟩ := returned run
    have two : I e2 g1 m x1 := by
      split at stop
      · cases Result.ok_injective stop
        exact C.stopped _ one
      · cases Result.ok_injective stop
        exact one
    obtain ⟨q,loop,run⟩ := returned run
    have three := occurrences C order (kept order (List.mem_of_getElem? read)) _ _ _ _ _ _ _ rfl two loop
    obtain ⟨l,_,run⟩ := returned run
    obtain ⟨it,start,run⟩ := returned run
    obtain ⟨it',again,pending⟩ := finishes (iter_runs l.written)
    cases Result.ok_injective (again.symm.trans start)
    obtain ⟨g3,walk,run⟩ := returned run
    obtain ⟨g4,put,run⟩ := returned run
    cases Result.ok_injective run
    exact C.publish (holders2 C _ _ _ _ _ pending three walk) put

/-- **What every step keeps holds after all selected bodies.** -/
private theorem Carries.prepared (C : Carries K sc f s I)
    (kept : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, K n) (state : I e g m x)
    (run : katlang_kernel.rewrite.prepared g m sc f s x e = .ok (h,u,y,e')) : I e' h u y := by
  have loop : ∀ (ids : List graph.Instance) (it : core.slice.iter.Iter graph.Instance)
      (g : graph.Graph) (m : overlay.Map) (x : budget.Meter) (e : rewrite.Rewrites), Rest it ids →
      I e g m x → katlang_kernel.rewrite.prepared_loop it g m sc f s.finished s.system.units
        s.system.equations s.system.earlier s.system.uses s.system.signatures s.system.conflicts
        s.system.order s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals
        s.ranges s.rounds s.classifications s.interrupted x e = .ok (h,u,y,e') → I e' h u y := by
    intro ids
    induction ids with
    | nil =>
      intro it g m x e pending state run
      rw [katlang_kernel.rewrite.prepared_loop.eq_def,exhausted pending,bind_ok] at run
      cases Result.ok_injective run
      exact state
    | cons id ids ih =>
      intro it g m x e pending state run
      obtain ⟨next,get,later⟩ := RustM2.more pending
      rw [katlang_kernel.rewrite.prepared_loop.eq_def,get,bind_ok] at run
      simp only [uncurry_apply_pair] at run
      obtain ⟨l,_,run⟩ := returned run
      obtain ⟨skip,_,run⟩ := returned run
      split at run
      · exact ih _ _ _ _ _ later state run
      obtain ⟨⟨b,x1⟩,spend,run⟩ := returned run
      have one := C.spend state spend
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨⟨e1,g1,m1,x2⟩,body,run⟩ := returned run
        simp only [uncurry_apply_pair] at run
        obtain ⟨g2,turn,run⟩ := returned run
        have two := C.turn (bodies C kept one body) turn
        split at run
        · cases Result.ok_injective run
          exact two
        · exact ih _ _ _ _ _ later two run
      · cases Result.ok_injective run
        exact C.stopped _ one
  unfold katlang_kernel.rewrite.prepared at run
  obtain ⟨it,start,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := finishes (iter_runs s.system.order)
  cases Result.ok_injective (again.symm.trans start)
  exact loop _ _ _ _ _ _ pending state run

/-- The same for the whole rewrite. The mark of a finished one changes nothing. -/
theorem Carries.applied (C : Carries K sc f s I) (complete : ∀ {e g m x} o, I e g m x → I {e with complete := o} g m x)
    (kept : s.finished = true → ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, K n)
    (state : ∀ e, rewrite.Rewrites.empty = .ok e → I e g m x)
    (run : katlang_kernel.rewrite.apply g m sc f s x = .ok (e',h,u,y)) : I e' h u y := by
  unfold katlang_kernel.rewrite.apply at run
  obtain ⟨e,new,run⟩ := returned run
  split at run
  · rename_i finished
    obtain ⟨b,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run
      exact state _ new
    · obtain ⟨⟨g1,m1,x1,e1⟩,done,run⟩ := returned run
      cases Result.ok_injective run
      exact complete _ (C.prepared (kept finished) (state _ new) done)
  · cases Result.ok_injective run
    exact state _ new

end RustM4.Configured.SourceKeeping
