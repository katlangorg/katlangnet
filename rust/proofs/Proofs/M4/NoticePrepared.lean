import Proofs.M4.NoticeBody

/-! Indexed diagnostics through the production rewrite. A refused
region is skipped. A work stop may preserve a partially rewritten
body, including its previously raised faults. -/

namespace RustM4.Reporting.Forward.Flow

open Aeneas.Std katlang_kernel Access.Root Access.Placement

abbrev Prepared (s : scope.Scopes)
    (call : Result (graph.Graph × overlay.Map × budget.Meter × rewrite.Rewrites)) :=
  Returns (fun p => Heads p.1 s ∧ Backed s p.2.2.2) call

set_option maxHeartbeats 850000 in
theorem preparedLoop (s f b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o) :
    ∀ iter g map meter result, Heads g s → Backed s result →
      Prepared s (rewrite.prepared_loop iter g map s f b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2
        v8 v9 v10 v11 i3 i4 o meter result) := by
  apply rewrite.prepared_loop.fixpoint_induct s f b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2
    v8 v9 v10 v11 i3 i4 o
    (motive := fun loop => ∀ iter g map meter result, Heads g s → Backed s result →
      Prepared s (loop iter g map meter result))
  · frame_admissible
  intro loop ih iter g map meter result heads prior
  dsimp only
  intro out run
  obtain ⟨⟨_,it⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run
    exact ⟨heads,prior⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · exact ih it g map meter result heads prior out run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact ⟨heads,prior⟩
  obtain ⟨⟨r,h,u,m⟩,write,run⟩ := returned run
  obtain ⟨valid,keep⟩ := body heads prior write
  obtain ⟨k,convert,run⟩ := returned run
  have next : Heads k s := keep.after (Keep.aliasBody _ _ _ _ _ _ convert)
  split at run
  · cases Result.ok_injective run
    exact ⟨next,valid⟩
  exact ih it k u m r next valid out run

theorem prepared {g map s f choices meter result g' map' meter' result'}
    (heads : Heads g s) (prior : Backed s result)
    (call : rewrite.prepared g map s f choices meter result = .ok (g',map',meter',result')) :
    Heads g' s ∧ Backed s result' := by
  rw [rewrite.prepared] at call
  obtain ⟨_,_,call⟩ := returned call
  exact preparedLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heads prior _ call

theorem applied {g map s f choices meter result g' map' meter'} (heads : Heads g s)
    (call : rewrite.apply g map s f choices meter = .ok (result,g',map',meter')) :
    Heads g' s ∧ Backed s result := by
  rw [rewrite.apply] at call
  obtain ⟨_,init,call⟩ := returned call
  have prior := Backed.empty s init
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    split at call
    · cases Result.ok_injective call
      exact ⟨heads,prior⟩
    obtain ⟨⟨_,_,_,_⟩,step,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨next,valid⟩ := prepared heads prior step
    exact ⟨next,valid⟩
  cases Result.ok_injective call
  exact ⟨heads,prior⟩

end RustM4.Reporting.Forward.Flow
