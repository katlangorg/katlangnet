import Proofs.M4.NoticeCache

/-! The general forwarding path counts distinct missing patterns by
the number of new table entries, even if a work limit interrupts the
walk. Existing entries are retained on both refusal paths. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel Access.Root

def Direct (os os' : Omissions) : Prop :=
  ∃ xs, os'.val = os.val ++ xs ∧ ∀ x ∈ xs, x.unless = none

variable {os os' os'' : Omissions}

theorem Direct.refl (os) : Direct os os := ⟨[],by simp,by simp⟩

theorem Direct.trans (one : Direct os os') (two : Direct os' os'') : Direct os os'' := by
  obtain ⟨xs,added,plain⟩ := one
  obtain ⟨ys,more,rest⟩ := two
  refine ⟨xs ++ ys,by simp [more,added],?_⟩
  intro x mem
  exact (List.mem_append.mp mem).elim (plain x) (rest x)

set_option maxHeartbeats 650000 in
theorem argumentsLoop (v b o v1 i i1 t c v3 arena scopes owner own first items) :
    ∀ src meter missing builder supplied j,
      Returns (fun p => Direct src p.1)
        (rewrite.forward.Rewrites.arguments_loop v b o v1 src i i1 t c v3 arena scopes owner
          meter own missing builder supplied first items j) := by
  apply rewrite.forward.Rewrites.arguments_loop.fixpoint_induct v b o v1 i i1 t c v3
    arena scopes owner own first items
    (motive := fun loop => ∀ src meter missing builder supplied j,
      Returns (fun p => Direct src p.1) (loop src meter missing builder supplied j))
  · frame_admissible
  intro loop ih src meter missing builder supplied j
  dsimp only
  intro result run
  split at run
  case' isTrue =>
    split at run
    case' isTrue =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨mid,m,k,u,used⟩,step,run⟩ := returned run
      have append : Direct src mid := by
        split at step
        case' isTrue =>
          obtain ⟨_,_,step⟩ := returned step
          split at step
          case' h_2 =>
            obtain ⟨_,_,step⟩ := returned step
            split at step
            · obtain ⟨_,_,step⟩ := returned step
              cases Result.ok_injective step
              exact .refl _
            · obtain ⟨_,_,step⟩ := returned step
              obtain ⟨_,_,step⟩ := returned step
              cases Result.ok_injective step
              exact .refl _
            · cases Result.ok_injective step
              exact .refl _
            obtain ⟨_,_,step⟩ := returned step
            obtain ⟨⟨⟨_,_⟩,_⟩,_,step⟩ := returned step
            obtain ⟨⟨_,_,_⟩,grow,step⟩ := returned step
            cases Result.ok_injective step
            split at grow
            · obtain ⟨_,_,grow⟩ := returned grow
              obtain ⟨⟨_,_⟩,_,grow⟩ := returned grow
              obtain ⟨_,pushed,grow⟩ := returned grow
              cases Result.ok_injective grow
              split at pushed
              · exact ⟨_,Host.pushedAny pushed,by simp⟩
              cases Result.ok_injective pushed
              exact .refl _
            cases Result.ok_injective grow
            exact .refl _
        all_goals
          cases Result.ok_injective step
          exact .refl _
      obtain ⟨j',_,run⟩ := returned run
      exact append.trans (ih mid m k u used j' result run)
  all_goals
    cases Result.ok_injective run
    exact .refl _

theorem arguments {src g s owner d budget out dest meter}
    (prior : ∀ b row m,
      rewrite.forward.Rewrites.refused_ordinary src g s owner d budget = .ok (b,row,m) →
        Backed s row)
    (call : rewrite.forward.Rewrites.arguments src g s owner d budget = .ok (out,dest,meter)) :
    Backed s dest := by
  rw [rewrite.forward.Rewrites.arguments] at call
  obtain ⟨⟨b,row,m⟩,read,call⟩ := returned call
  have ix := prior b row m read
  simp only [uncurry_apply_pair] at call
  split at call
  · cases Result.ok_injective call
    exact ix
  split at call
  · cases Result.ok_injective call
    exact ix
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,loop,call⟩ := returned call
  obtain ⟨xs,add,plain⟩ :=
    argumentsLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop
  simp only [uncurry_apply_pair] at call
  split at call
  · simp only [lift,bind_ok] at call
    obtain ⟨_,push,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨ix.1.direct add plain push,ix.2.extend add⟩
  have kept := And.intro (ix.1.extend add) (ix.2.extend add)
  split at call
  · split at call <;> cases Result.ok_injective call <;> exact kept
  cases Result.ok_injective call
  exact kept

end RustM4.Reporting.Forward
