import Proofs.M4.SourceScheduledChecksFixed
import Proofs.M4.SourceScheduledSettlementProject

/-! The climbs through the levels. All of them pass each level once, since
an inline open block goes on in the body that opens it. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

theorem View.absence_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    scope.deferred.Scopes.fixed_absence s g i ⦃ _ => True ⦄ := by
  have climb : ∀ {k o}, Climb s k o →
      scope.deferred.Scopes.fixed_absence_loop o s g ⦃ _ => True ⦄ := by
    intro k o up
    induction up with
    | top =>
      rw [scope.deferred.Scopes.fixed_absence_loop.eq_def]
      quick
    | @up k i l read rest ih =>
      have low := Climb.inside v.ground (.up read rest)
      have here := (SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read
      rw [scope.deferred.Scopes.fixed_absence_loop.eq_def]
      dsimp only
      rw [here,bind_ok]
      split
      · quick
      go v.body low as a _
      refine via (fun _ => True) (by quick) fun b _ => ?_
      split
      · exact ih
      · quick
  exact climb (v.ground.climb i low)

theorem View.undescribed_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    reports.validation.undescribed s i ⦃ _ => True ⦄ := by
  have climb : ∀ {k o}, Climb s k o →
      reports.validation.undescribed_loop o s ⦃ _ => True ⦄ := by
    intro k o up
    induction up with
    | top =>
      rw [reports.validation.undescribed_loop.eq_def]
      quick
    | @up k i l read rest ih =>
      have here := (SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read
      rw [reports.validation.undescribed_loop.eq_def]
      dsimp only
      rw [here,bind_ok]
      split
      · quick
      refine via (fun _ => True) (by quick) fun b _ => ?_
      split
      · quick
      · exact ih
  exact climb (v.ground.climb i low)

private def over (s : scope.Scopes) (g : graph.Graph) (l : scope.Level) : Result Bool :=
  match l.ingress with
  | none => scope.deferred.Scopes.fixed_text_loop l.parent s g
  | some i =>
    match i with
    | .Prelude => scope.deferred.Scopes.fixed_text_loop l.parent s g
    | .Math => scope.deferred.Scopes.fixed_text_loop l.parent s g
    | .Root => scope.deferred.Scopes.fixed_text_loop l.parent s g
    | .Member _ => scope.deferred.Scopes.fixed_text_loop l.parent s g
    | .Arm _ _ => scope.deferred.Scopes.fixed_text_loop l.parent s g
    | .Block _ => scope.deferred.Scopes.fixed_text_loop l.parent s g
    | .Inline n => do
      let o ← scope.Scopes.site s n
      match o with
      | none => scope.deferred.Scopes.fixed_text_loop l.parent s g
      | some site => scope.deferred.Scopes.fixed_text_loop (some site.owner) s g

private theorem over_runs {l : scope.Level}
    (ih : scope.deferred.Scopes.fixed_text_loop (onward s l) s g ⦃ _ => True ⦄) :
    over s g l ⦃ _ => True ⦄ := by
  unfold over
  unfold onward at ih
  cases eq : l.ingress with
  | none => simpa [eq] using ih
  | some x =>
    cases x with
    | Inline n =>
      simp only [eq] at ih
      dsimp only
      have here : scope.Scopes.site s n = .ok ((s.sites.val[n.val]?).getD none) := by
        simp only [scope.Scopes.site,fetch,deref_val,bind_ok]
        cases s.sites.val[n.val]? <;> rfl
      rw [here,bind_ok]
      cases hit : s.sites.val[n.val]? with
      | none => simpa [hit] using ih
      | some r => cases r <;> simpa [hit] using ih
    | _ => simpa [eq] using ih

theorem View.text_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    scope.deferred.Scopes.fixed_text s g i ⦃ _ => True ⦄ := by
  have climb : ∀ {k o}, Upward s k o →
      scope.deferred.Scopes.fixed_text_loop o s g ⦃ _ => True ⦄ := by
    intro k o up
    induction up with
    | top =>
      rw [scope.deferred.Scopes.fixed_text_loop.eq_def]
      quick
    | @up k i l read rest ih =>
      have low : i.val < p.bodies.val.length :=
        v.ground.levels ▸ (List.getElem?_eq_some_iff.mp read).choose
      have here := (SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read
      have next := over_runs ih
      rw [scope.deferred.Scopes.fixed_text_loop.eq_def]
      dsimp only
      rw [here,bind_ok]
      split
      · quick
      go v.body low as a _
      refine via (fun _ => True) (by quick) fun b _ => ?_
      split
      · quick
      split
      · exact next
      split
      · quick
      · exact next
  obtain ⟨k,up⟩ := v.upward i low
  exact climb up

private theorem completed_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (n : graph.Name) :
    scope.Scopes.completed s g i n ⦃ _ => True ⦄ := by
  unfold scope.Scopes.completed
  go level_runs v.ground low as l _
  refine via (fun _ => True) (by quick) fun b _ => ?_
  refine via (fun _ => True) ?_ fun ps _ => ?_
  · split
    · quick
    · go v.body low as a _
      quick
  · go index_runs v.ground.captures ps n as o _
    quick

/-- The nearest list that takes a declared name. -/
private def taken (g : graph.Graph) (s : scope.Scopes) (i owner : graph.Instance) (n : graph.Name)
    (l : scope.Level) : Result (Option (graph.Instance × scope.Binding)) := do
  let o ← scope.Scopes.completed s g owner n
  match o with
  | none => reports.validation.conflicting_loop l.parent g s i n
  | some b1 =>
    let a ← graph.Graph.body g owner
    let written ← match a.kind with
      | .Inferred => ok false
      | .Written => ok true
      | .Branch => ok true
      | .Family => ok false
      | .Alias _ _ _ => ok false
      | .Native _ => ok false
    if written then ok (some (owner, b1))
    else
      let b2 ← scope.deferred.Scopes.fixed_text s g owner
      if b2 then ok (some (owner, b1)) else ok none

theorem View.conflicting_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (n : graph.Name) :
    reports.validation.conflicting g s i n ⦃ _ => True ⦄ := by
  have climb : ∀ {k o}, Climb s k o →
      reports.validation.conflicting_loop o g s i n ⦃ _ => True ⦄ := by
    intro k o up
    induction up with
    | top =>
      rw [reports.validation.conflicting_loop.eq_def]
      quick
    | @up k j l read rest ih =>
      have low := Climb.inside v.ground (.up read rest)
      have here := (SourceScheduledTables.level_iff (s := s) (i := j) l).mpr read
      have next : taken g s i j n l ⦃ _ => True ⦄ := by
        unfold taken
        go completed_runs v low n as o _
        cases o with
        | none => exact ih
        | some b1 =>
          dsimp only
          go v.body low as a _
          refine via (fun _ => True) (by quick) fun b _ => ?_
          split
          · quick
          go v.text_runs low as b2 _
          quick
      rw [reports.validation.conflicting_loop.eq_def]
      dsimp only
      rw [here,bind_ok]
      refine via (fun _ => True) (by quick) fun b _ => ?_
      split
      · split
        · quick
        · exact next
      · exact next
  exact climb (v.ground.climb i low)

end RustM4.Configured.SourceScheduledChecks
