import Proofs.M4.SourceSettlingHalting
import Proofs.M4.SourceRecordingSolved

/-! A resolution within its limits ran all its stages without a stop. So its
program, map and meter are those of the rewrite, and its scopes and
structural facts are those of the settlement. -/

namespace RustM4.Configured.SourceSettling

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open SourceAdmission.SourceBranches

variable {l : Loaded} {a b : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n z : budget.Meter} {g h p : graph.Graph} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites}

/-- A failed meter leaves the selection unfinished, and the meter stays as it was. -/
private theorem stopped_choice (state : Schedule.Chosen l a s f k m g t h c n)
    (stop : m.failure ≠ none) : c.finished = false ∧ n = m := by
  obtain ⟨⟨⟨_,⟨old,start⟩,_⟩,_⟩,run,skip⟩ := state
  by_cases clear : a.structural = none
  · have call := run clear
    unfold signature.complete at call
    obtain ⟨v,make,call⟩ := returned call
    have idle : v.finished = false := by
      unfold signature.Selection.reopen at make
      obtain ⟨_,_,make⟩ := returned make
      obtain ⟨_,_,make⟩ := returned make
      cases Result.ok_injective make
      rfl
    split at call
    · obtain ⟨x,failed⟩ := Option.ne_none_iff_exists'.mp stop
      simp only [failed,core.option.Option.is_some,Option.isSome_some,↓reduceIte] at call
      cases Result.ok_injective call
      exact ⟨idle,rfl⟩
    · cases Result.ok_injective call
      exact ⟨idle,rfl⟩
  · rw [(skip clear).2.1,(skip clear).2.2]
    exact ⟨(begin_idle start).1,rfl⟩

/-- A clean meter at the end was clean after the settlement. -/
theorem unspoiled (state : Schedule.Rewrote l a s f k m g t h c n r p u z)
    (clean : z.failure = none) : m.failure = none := by
  by_contra stop
  obtain ⟨off,same⟩ := stopped_choice state.toChosen stop
  have run := state.rewrote
  unfold rewrite.apply at run
  obtain ⟨e,_,last⟩ := returned run
  rw [off] at last
  cases Result.ok_injective last
  exact stop (same ▸ clean)

/-- The stages of a resolution that stayed within its limits. -/
theorem resolved (input : Schedule.Input l) {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (call : resolve a l.root = .ok b)
    (clean : b.meter.failure = none) :
    b.root = a.root ∧ ∃ k m g t h c n r,
      Schedule.Rewrote l a b.scopes b.facts k m g t h c n r b.program b.map b.meter := by
  obtain ⟨_,_,_,_,_,_,_,_,_,run⟩ := SourceRecording.solved input start call clean
  exact ⟨run.root,_,_,_,_,_,_,_,_,run.stages⟩

end RustM4.Configured.SourceSettling
