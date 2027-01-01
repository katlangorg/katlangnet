import Proofs.M4.SourceReplayingRewrite

/-! A planned selection stays within the limits of its rewrite. The same holds for the recovery of a
selection that stopped at a clause that waits. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel SourceScheduledSettlement SourceChoosing SourceSettling

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts} {k : «structure».solve.Layers}
  {m n b : budget.Meter} {g h : graph.Graph} {t : overlay.Map} {c : signature.Selection}
  {R : graph.Node → Prop} {W : graph.Instance → Nat}

theorem Lasting.concise (x : Lasting h s t R W c) : Concise h c := ⟨x.external,x.brief,x.short,x.asked⟩

/-- Every kept expression has a tree. -/
theorem Lasting.visited (x : Lasting h s t R W c) : ∀ v ∈ c.system.rows.val, Stored h t R v := by
  intro v mem
  obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp mem
  have small : i ≤ Usize.max := low.le.trans c.system.rows.property
  obtain ⟨j,at_⟩ : ∃ j : graph.Instance, j.val = i := ⟨Usize.ofNatCore i (by
    have := Nat.two_pow_pos System.Platform.numBits
    simp [Usize.max,Usize.numBits] at small ⊢
    omega),rfl⟩
  exact (x.filed j _ (by rw [at_]; exact List.getElem?_eq_getElem low)).1

/-- **The selection leaves what the rewrite needs.** -/
theorem source_choice_suffices (q : Assured) : Sufficing where
  concise := fun _ _ _ _ _ _ _ _ _ _ _ state done => by
    obtain ⟨_,_,_,_,_,_,_,x⟩ := decided_finished q state done
    exact x.concise
  limit := fun _ _ _ _ _ _ _ _ _ _ _ state clean => by
    obtain ⟨_,_,x,y⟩ := decided_clean q state clean
    rw [y.later.max_storage]
    exact x.limit
  few := fun _ _ _ _ _ m _ _ _ _ _ state good => by
    by_cases clean : m.failure = none
    · obtain ⟨_,_,_,y⟩ := decided_clean q state clean
      exact y.few good
    · rw [(decided_failed q state clean).2.1] at good
      exact absurd good clean
  skipped := fun _ _ _ _ _ _ _ _ _ _ _ state bad => by
    obtain ⟨same,still,idle,_⟩ := decided_failed q state bad
    exact ⟨same,still,idle⟩
  visited := fun _ _ _ _ _ _ _ _ _ _ _ state done => by
    obtain ⟨_,_,_,_,_,_,_,x⟩ := decided_finished q state done
    exact x.visited

/-- **The recovery leaves it too.** -/
theorem source_choice_revives (q : Assured) : Reviving := by
  intro l a s f k m g t h c n state stop b apart p d z run good
  obtain ⟨clean,_,_,more,later,W,D,x,y⟩ := decided_stopped q state stop
  unfold budget.Meter.apart at apart
  have fresh := Result.ok_injective apart
  have limit : b.max_storage.val ≤ 16777216 := by rw [←fresh]; dsimp only; rw [later.max_storage]; exact x.limit
  have work : 7 * b.max_work.val < Usize.max := by rw [←fresh]; dsimp only; rw [later.max_work]; exact x.work
  obtain ⟨ns,Q,ready⟩ := y.poised q.grouping b limit work
  obtain ⟨⟨p',d',z'⟩,again,r⟩ := finishes (prepare_runs q.conclude q.demand ready)
  cases Result.ok_injective (again.symm.trans run)
  change Rendered h t (Placed s) W _ _ _ _ _ _ _ _ _ ns c b p d z at r
  obtain ⟨⟨p',d',z'⟩,again,wide,rest⟩ := finishes (source_choice_recovers q state stop (b := b)
    (by unfold budget.Meter.apart; rw [fresh]))
  cases Result.ok_injective (again.symm.trans run)
  obtain ⟨_,_,elected,listed⟩ := rest good
  have lasting := r.lasting y good le_rfl le_rfl
  exact ⟨clean,wide,elected,lasting.concise,by rw [r.later.max_storage]; exact limit,listed,lasting.visited⟩

end RustM4.Configured.SourceReplaying
