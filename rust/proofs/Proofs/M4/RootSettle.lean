import Proofs.M4.RootFinish

namespace RustM4.Ownership.Settlement

open Aeneas.Std katlang_kernel Access.Root RustM2
open katlang_kernel.«structure»

variable (root : graph.Instance) (g : graph.Graph)

theorem ordered (f : Facts) :
    ∀ s i, RootIndex s root → Returns (fun p => RootIndex (Deferred.after p) root)
      («structure».order.Facts.order_inputs_loop2 f g s i) := by
  apply «structure».order.Facts.order_inputs_loop2.fixpoint_induct f g
    (motive := fun loop => ∀ s i, RootIndex s root →
      Returns (fun p => RootIndex (Deferred.after p) root) (loop s i))
  · frame_admissible
  · intro loop ih s i h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine carry (published root _ _ _ _) ?_ ?_; assumption; intro _ ok)
      | root_step

theorem order_inputs (f : Facts) (s : scope.Scopes) :
    RootIndex s root → Returns (fun p => RootIndex p.2 root)
      («structure».order.Facts.order_inputs f g s) := by
  intro h
  unfold «structure».order.Facts.order_inputs
  repeat' first
    | (refine carry (ordered root g _ _ _) ?_ ?_; assumption;
       rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ ok; refine Deferred.final ?_; exact ok)
    | root_step

theorem uncertainty (f : Facts) :
    ∀ s i, RootIndex s root → Returns (fun p => RootIndex (Deferred.after p) root)
      («structure».deferred.Facts.opened_verdicts_loop f g s i) := by
  apply «structure».deferred.Facts.opened_verdicts_loop.fixpoint_induct f g
    (motive := fun loop => ∀ s i, RootIndex s root →
      Returns (fun p => RootIndex (Deferred.after p) root) (loop s i))
  · frame_admissible
  · intro loop ih s i h out run
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨l,atLevel,run⟩ := returned run
      obtain ⟨v,flags,run⟩ := returned run
      obtain ⟨k,_,run⟩ := returned run
      refine ih {s with levels := v} k ?_ _ run
      split at flags
      · obtain ⟨b,_,flags⟩ := returned flags
        split at flags
        · cases hit : s.levels.val[id.val]? with
          | none => simp [scope.Scopes.level,fetch,hit] at atLevel
          | some l' =>
            have get : core.slice.Slice.get_mut
                (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice id =
                .ok (s.levels.val[id.val]?,s.levels.slice.set_opt id) := RustM3.update _ _
            simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,hit] at flags
            cases Result.ok_injective flags
            exact h.edit (Ownership.edit hit) {l' with uncertain_open := true} rfl
        · cases Result.ok_injective flags; exact h
      · cases Result.ok_injective flags; exact h

theorem opened (f : Facts) (s : scope.Scopes) :
    RootIndex s root → Returns (fun t => RootIndex t root)
      («structure».deferred.Facts.opened_verdicts f g s) := by
  intro h
  unfold «structure».deferred.Facts.opened_verdicts
  refine carry (uncertainty root g f _ _) ?_ ?_
  · exact h
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ ok
  refine Deferred.final ?_
  exact ok

end RustM4.Ownership.Settlement

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Access.Root Settlement

theorem RootIndex.settled {g s f l m t u k v root}
    (h : RootIndex s root)
    (ok : «structure».settle g s f l m = .ok (t,u,k,v)) : RootIndex t root := by
  unfold «structure».settle at ok
  obtain ⟨f',_,ok⟩ := returned ok
  obtain ⟨⟨a,b,c,clock⟩,run,ok⟩ := returned ok
  have ha : RootIndex a root := solved root g s f' l m h _ run
  change (if core.option.Option.is_none clock.failure then (do
    let (fresh,next) ← «structure».order.Facts.order_inputs b g a
    let empty ← alloc.vec.Vec.is_empty next.regions
    if empty then .ok (next,fresh,c,clock)
    else do
      let z ← «structure».deferred.Facts.opened_verdicts fresh g next
      .ok (z,fresh,c,clock))
    else .ok (a,b,c,clock)) = Result.ok (t,u,k,v) at ok
  split at ok
  · obtain ⟨⟨facts,y⟩,inputs,ok⟩ := returned ok
    have hy : RootIndex y root := order_inputs root g b a ha _ inputs
    obtain ⟨_,_,ok⟩ := returned ok
    split at ok
    · cases Result.ok_injective ok; exact hy
    · obtain ⟨z,done,ok⟩ := returned ok
      cases Result.ok_injective ok
      exact opened root g _ y hy _ done
  · cases Result.ok_injective ok; exact ha

end RustM4.Ownership
