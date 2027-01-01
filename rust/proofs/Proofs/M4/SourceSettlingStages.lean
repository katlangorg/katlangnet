import Proofs.M4.SourceSettlingFalling
import Proofs.M4.SourceSettlingHalting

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

/-- A rewrite with a clean meter is complete, or it never began. -/
private theorem told (run : rewrite.apply h t s f c n = .ok (r,p,u,z)) (clean : z.failure = none) :
    r.complete = true ∨ (r.stopped = none ∧ z = n) := by
  unfold rewrite.apply at run
  obtain ⟨e,new,last⟩ := returned run
  have blank : e.stopped = none := by
    simp only [rewrite.Rewrites.empty,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
      bind_ok] at new
    cases Result.ok_injective new
    rfl
  split at last
  · obtain ⟨b,_,last⟩ := returned last
    split at last
    · cases Result.ok_injective last
      exact .inr ⟨blank,rfl⟩
    · obtain ⟨⟨_,_,_,_⟩,_,last⟩ := returned last
      cases Result.ok_injective last
      exact .inl (by simp [clean])
  · cases Result.ok_injective last
    exact .inr ⟨blank,rfl⟩

/-- The stages of a resolution that stayed within its limits. -/
theorem resolved (input : Schedule.Input l) {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (call : resolve a l.root = .ok b)
    (clean : b.meter.failure = none) :
    b.root = a.root ∧ ∃ k m g t h c n r,
      Schedule.Rewrote l a b.scopes b.facts k m g t h c n r b.program b.map b.meter := by
  unfold resolve at call
  obtain ⟨⟨s,f,k,m⟩,settle,call⟩ := returned call
  obtain ⟨d,_,call⟩ := returned call
  obtain ⟨x,extend,call⟩ := returned call
  obtain ⟨⟨g,t⟩,detect,call⟩ := returned call
  obtain ⟨⟨h,n,c⟩,choose,call⟩ := returned call
  obtain ⟨⟨r,p,u,z⟩,rewrote,call⟩ := returned call
  obtain ⟨⟨p',z',u',e,r'⟩,reports,tail⟩ := returned call
  have same : p' = p ∧ z' = z ∧ u' = u ∧ r' = r := by
    split at reports
    · obtain ⟨_,_,reports⟩ := returned reports
      obtain ⟨⟨_,_⟩,inner,reports⟩ := returned reports
      cases Result.ok_injective reports
      split at inner
      · obtain ⟨_,_,inner⟩ := returned inner
        cases Result.ok_injective inner
        exact ⟨rfl,rfl,rfl,rfl⟩
      · cases Result.ok_injective inner
        exact ⟨rfl,rfl,rfl,rfl⟩
    · cases Result.ok_injective reports
      exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
  obtain ⟨o,_,tail⟩ := returned tail
  have state : Schedule.Rewrote l a s f k m g t h c n r' p' u' z' := by
    refine ⟨⟨⟨⟨input,⟨old,start⟩,settle⟩,x,extend,fun yes => ?_,fun no => ?_⟩,fun yes => ?_,
      fun no => ?_⟩,rewrote⟩
    · simp only [yes,core.option.Option.is_none,Option.isNone_none,↓reduceIte] at detect
      obtain ⟨⟨_,_⟩,go,last⟩ := returned detect
      cases Result.ok_injective last
      exact go
    · obtain ⟨_,failed⟩ := Option.ne_none_iff_exists'.mp no
      simp only [failed,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,
        ↓reduceIte] at detect
      cases Result.ok_injective detect
      exact ⟨rfl,rfl⟩
    · simp only [yes,core.option.Option.is_none,Option.isNone_none,↓reduceIte] at choose
      obtain ⟨⟨_,_,_⟩,go,last⟩ := returned choose
      cases Result.ok_injective last
      exact go
    · obtain ⟨_,failed⟩ := Option.ne_none_iff_exists'.mp no
      simp only [failed,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,
        ↓reduceIte] at choose
      cases Result.ok_injective choose
      exact ⟨rfl,rfl,rfl⟩
  have all : b.root = a.root ∧ b.scopes = s ∧ b.facts = f ∧ b.program = p' ∧ b.map = u' ∧
      b.meter = z' := by
    split at tail
    · obtain ⟨_,_,tail⟩ := returned tail
      cases Result.ok_injective tail
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rename_i open_
    have spent : ∀ v, report_prefix {a with
        deferred := d, program := p', scopes := s, facts := f, meter := z', map := u',
        selection := c, reports := o, rewrites := r'} = .ok v → v.meter = z' := by
      intro v again
      unfold report_prefix at again
      obtain ⟨_,_,again⟩ := returned again
      obtain ⟨⟨_,_,_⟩,_,again⟩ := returned again
      simp only [uncurry_apply_pair] at again
      split at again
      · obtain ⟨⟨_,_,_,_⟩,_,again⟩ := returned again
        obtain ⟨_,_,again⟩ := returned again
        split at again
        · obtain ⟨_,_,again⟩ := returned again
          cases Result.ok_injective again
          rfl
        · cases Result.ok_injective again
          rfl
      · cases Result.ok_injective again
        rfl
    dsimp only at tail
    split at tail
    · rename_i halted
      obtain ⟨_,_,tail⟩ := returned tail
      have bad : z'.failure ≠ none := fun fine => by
        rcases told rewrote fine with full | none
        · exact open_ full
        · simp [none.1] at halted
      split at tail
      · obtain ⟨_,_,tail⟩ := returned tail
        cases Result.ok_injective tail
        exact (bad clean).elim
      split at tail
      · obtain ⟨v,again,tail⟩ := returned tail
        cases Result.ok_injective tail
        exact (bad (spent v again ▸ clean)).elim
      cases Result.ok_injective tail
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · split at tail
      · rename_i halted
        obtain ⟨v,again,tail⟩ := returned tail
        cases Result.ok_injective tail
        have fine : z'.failure = none := spent v again ▸ clean
        rcases told rewrote fine with full | idle
        · exact (open_ full).elim
        · exact (interrupted_fails state.toChosen (by
            intro no
            simp [no] at halted) (idle.2 ▸ fine)).elim
      cases Result.ok_injective tail
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨root,rfl,rfl,rfl,rfl,rfl⟩ := all
  exact ⟨root,_,_,_,_,_,_,_,_,state⟩

end RustM4.Configured.SourceSettling
