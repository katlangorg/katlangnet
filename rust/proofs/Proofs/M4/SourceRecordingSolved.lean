import Proofs.M4.SourceScheduleResolve

/-! All calls of a resolution that stayed within its limits, with the
declarations that it kept and the reports that it made. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open SourceAdmission.SourceBranches SourceSettling

variable {l : Loaded} {a b : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n z : budget.Meter} {g h p : graph.Graph} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites} {e o : reports.Reports}

/-- What the calls of one resolution returned. -/
structure Solved (l : Loaded) (a b : Analysis) (k : «structure».solve.Layers) (m : budget.Meter)
    (g : graph.Graph) (t : overlay.Map) (h : graph.Graph) (c : signature.Selection)
    (n : budget.Meter) (e o : reports.Reports) : Prop where
  stages : Schedule.Rewrote l a b.scopes b.facts k m g t h c n b.rewrites b.program b.map b.meter
  kept : materialization.Deferred.retain {a.deferred with layers := k} a.program b.scopes
    a.prelude = .ok b.deferred
  detected : Schedule.Detected l a b.scopes b.facts m b.rewrites b.program b.map b.meter e
  announced : Schedule.Announced b.scopes c b.program e o
  formed : b.reports = o ∨
    reports.formation.Reports.rewrite o b.program c b.scopes b.rewrites b.facts b.map = .ok b.reports
  selection : b.selection = c
  root : b.root = a.root

/-- Prefix recovery can add an unconfirmed verdict. It cannot turn a
failed operation into a clean one. -/
theorem prefix_clear (again : report_prefix a = .ok b) (fine : b.meter.failure = none) :
    a.meter.failure = none := by
  unfold report_prefix at again
  obtain ⟨_,_,again⟩ := returned again
  obtain ⟨⟨_,_,clock⟩,_,again⟩ := returned again
  obtain ⟨⟨paid,why⟩,record,again⟩ := returned again
  have back : paid.failure = none → a.meter.failure = none := by
    cases off : clock.failure with
    | none =>
      rw [off] at record
      cases Result.ok_injective record
      exact id
    | some stop =>
      cases stop <;> simp only [off,bind_ok] at record <;>
        cases Result.ok_injective record <;> first | exact id | simp
  apply back
  simp only [uncurry_apply_pair] at again
  split at again
  · obtain ⟨⟨_,_,_,_⟩,_,again⟩ := returned again
    obtain ⟨_,_,again⟩ := returned again
    split at again
    · obtain ⟨_,_,again⟩ := returned again
      cases Result.ok_injective again
      exact fine
    cases Result.ok_injective again
    exact fine
  cases Result.ok_injective again
  exact fine

/-- The calls of a resolution that stayed within its limits. -/
theorem solved (input : Schedule.Input l) {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (call : resolve a l.root = .ok b)
    (clean : b.meter.failure = none) :
    ∃ k m g t h c n e o, Solved l a b k m g t h c n e o := by
  unfold resolve at call
  obtain ⟨⟨s,f,k,m⟩,settle,call⟩ := returned call
  obtain ⟨d,kept,call⟩ := returned call
  obtain ⟨x,extend,call⟩ := returned call
  obtain ⟨⟨g,t⟩,detect,call⟩ := returned call
  obtain ⟨⟨h,n,c⟩,choose,call⟩ := returned call
  obtain ⟨⟨r,p,u,z⟩,rewrote,call⟩ := returned call
  obtain ⟨⟨p',z',u',e,r'⟩,reported,tail⟩ := returned call
  have same : p' = p ∧ u' = u ∧ r' = r ∧ Schedule.Detected l a s f m r p u z e ∧
      (z'.failure = none → z' = z) := by
    split at reported
    · rename_i yes
      have fine : m.failure = none := by simpa [core.option.Option.is_none] using yes
      obtain ⟨b1,ask,reported⟩ := returned reported
      obtain ⟨⟨_,_,_⟩,inner,reported⟩ := returned reported
      cases Result.ok_injective reported
      split at inner
      · rename_i on
        obtain ⟨⟨_,_⟩,go,inner⟩ := returned inner
        cases Result.ok_injective inner
        refine ⟨rfl,rfl,rfl,⟨fun _ => ⟨_,go⟩,fun no => (no ⟨fine,on ▸ ask⟩).elim⟩,?_⟩
        intro free
        by_cases stopped : z.failure = none
        · obtain ⟨_,last,_,_,eq⟩ := EvidenceClock.source_evidence_detection go
          rw [eq,stopped] at free ⊢
          change last.uses.meter.failure = none at free
          change {z with failure := last.uses.meter.failure} = z
          rw [free,← stopped]
        exact EvidenceClock.source_evidence_first go stopped
      · rename_i off
        cases Result.ok_injective inner
        refine ⟨rfl,rfl,rfl,⟨fun yes => ?_,fun _ => rfl⟩,fun _ => rfl⟩
        cases Result.ok_injective (ask.symm.trans yes.2)
        exact (off rfl).elim
    · rename_i no
      cases Result.ok_injective reported
      refine ⟨rfl,rfl,rfl,⟨fun yes => ?_,fun _ => rfl⟩,fun _ => rfl⟩
      simp [yes.1,core.option.Option.is_none] at no
  obtain ⟨rfl,rfl,rfl,noted,saved⟩ := same
  obtain ⟨o,announce,tail⟩ := returned tail
  have early : z'.failure = none := by
    split at tail
    · obtain ⟨_,_,tail⟩ := returned tail
      cases Result.ok_injective tail
      exact clean
    dsimp only at tail
    split at tail
    case' isTrue =>
      obtain ⟨_,_,tail⟩ := returned tail
      split at tail
      · obtain ⟨_,_,tail⟩ := returned tail
        cases Result.ok_injective tail
        exact clean
    all_goals
      split at tail
      · obtain ⟨_,again,tail⟩ := returned tail
        cases Result.ok_injective tail
        exact prefix_clear again clean
      cases Result.ok_injective tail
      exact clean
  obtain rfl := saved early

  have announced : Schedule.Announced s c p' e o := by
    split at announce
    · rename_i done
      exact ⟨fun _ => announce,fun no => (no (.inl done)).elim⟩
    · rename_i open_
      dsimp only at announce
      split at announce
      · rename_i some
        refine ⟨fun _ => announce,fun no => (no (.inr ?_)).elim⟩
        intro none
        simp [none,core.option.Option.is_some] at some
      · rename_i none
        refine ⟨fun yes => ?_,fun _ => (Result.ok_injective announce).symm⟩
        rcases yes with yes | yes
        · exact (open_ yes).elim
        · obtain ⟨_,same⟩ := Option.ne_none_iff_exists'.mp yes
          simp [same,core.option.Option.is_some] at none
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
  split at tail
  · obtain ⟨_,form,tail⟩ := returned tail
    cases Result.ok_injective tail
    exact ⟨_,_,_,_,_,_,_,_,_,state,kept,noted,announced,.inr form,rfl,rfl⟩
  rename_i incomplete
  obtain ⟨idle,unchanged⟩ := (Schedule.rewrite_clean rewrote early).resolve_left incomplete
  have quiet : c.interrupted = none := by
    by_contra halted
    exact interrupted_fails state.toChosen halted (unchanged ▸ early)
  simp only [idle,quiet,core.option.Option.is_some,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte] at tail
  cases Result.ok_injective tail
  exact ⟨_,_,_,_,_,_,_,_,_,state,kept,noted,announced,.inl rfl,rfl,rfl⟩

end RustM4.Configured.SourceRecording
