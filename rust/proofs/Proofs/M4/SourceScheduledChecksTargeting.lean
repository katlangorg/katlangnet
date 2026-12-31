import Proofs.M4.SourceScheduledChecksLevels

/-! The check of one open target. It follows the written path twice, once
to its head and once to the first receiver that names no provider. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

private theorem outermost (v : View p g s f) : ∀ h (n : graph.Node), h ≤ 1024 → Tall p h n →
    reports.validation.check_target_loop g n ⦃ m => Written p m ⦄ := by
  intro h
  induction h with
  | zero => intro n _ t; cases t
  | succ h ih =>
    intro n le t
    have whole : Written p n := t.weaken le
    obtain ⟨e,read,_⟩ := whole.sound
    rw [reports.validation.check_target_loop.eq_def,(Admit.expr_iff ..).mpr (v.up read),bind_ok]
    cases eq : e.term
    case Dot r k y o c =>
      cases o with
      | some _ => exact returns rfl whole
      | none => exact ih r (by omega) (receiver_tall t read eq)
    all_goals exact returns rfl whole

private theorem blamed (v : View p g s f) : ∀ h (n : graph.Node), h ≤ 1024 → Tall p h n →
    reports.validation.first_invalid_loop g f n ⦃ _ => True ⦄ := by
  intro h
  induction h with
  | zero => intro n _ t; cases t
  | succ h ih =>
    intro n le t
    have whole : Written p n := t.weaken le
    obtain ⟨e,read,_⟩ := whole.sound
    rw [reports.validation.first_invalid_loop.eq_def,(Admit.expr_iff ..).mpr (v.up read),bind_ok]
    cases eq : e.term
    case Dot r k y o c =>
      have down := receiver_tall t read eq
      dsimp only
      go reference_runs v.held (down.weaken (by omega) : Written p r) as z _
      refine via (fun _ => True) (by quick) fun b _ => ?_
      split
      · exact ih r (by omega) down
      · quick
    all_goals
      dsimp only
      rw [bind_ok]
      quick

private theorem unknown_runs (v : View p g s f) {n : graph.Node} (h : Written p n) :
    reports.validation.unknown g f n ⦃ _ => True ⦄ := by
  unfold reports.validation.unknown
  go v.expr h as e ⟨_,sound⟩
  cases t : e.term <;> rw [t] at sound <;> try quick
  dsimp only
  go reference_runs v.held sound.1 as r ⟨_,good⟩
  cases r.open <;> try quick
  dsimp only
  unfold «structure».Facts.branch_member
  go index_runs v.held.branches _ _ as o _
  quick

private theorem builtin_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) : reports.validation.builtin g i ⦃ _ => True ⦄ := by
  unfold reports.validation.builtin
  go v.body low as a _
  quick

private theorem provider_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (n : graph.Node) :
    reports.validation.provider g i n ⦃ _ => True ⦄ := by
  unfold reports.validation.provider
  go v.body low as a ⟨_,ok⟩
  go builtin_runs v low as b _
  split
  · quick
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · quick
  go items_runs ok.2.2.1 as ps _
  quick

private def answered (f : «structure».Facts) (g : graph.Graph) (s : scope.Scopes) (n : graph.Node) :
    Result (Option reports.validation.Failure) := do
  let o ← «structure».opens.Facts.published_open f g s n
  match o with
  | .Pending => ok none
  | .Invalid => reports.validation.first_invalid g f n
  | .Parameter _ => ok none
  | .Missing step => reports.validation.unknown g f step
  | .Private step => do
    let e ← graph.Graph.expr g step
    match e.term with
    | .Number _ => ok none
    | .Text _ _ => ok none
    | .Boolean _ => ok none
    | .Empty => ok none
    | .Read _ => ok none
    | .Parameter _ => ok none
    | .Hole => ok none
    | .Grace _ _ _ => ok none
    | .Block _ => ok none
    | .Capture _ => ok none
    | .List _ => ok none
    | .Call _ _ => ok none
    | .Dot receiver member _ _ _ => ok (some (.Private receiver member))
    | .Select _ _ => ok none
    | .Spread _ _ => ok none
    | .Unary _ _ => ok none
    | .Binary _ _ _ => ok none
    | .Comparison _ _ => ok none
  | .Provider id => reports.validation.provider g id n

private theorem answered_runs (v : View p g s f) {n : graph.Node} (h : Written p n) :
    answered f g s n ⦃ _ => True ⦄ := by
  unfold answered
  go v.open_runs h as o ok
  cases o
  case Invalid => exact blamed v 1024 n le_rfl h
  case Missing => exact unknown_runs v ok
  case Provider => exact provider_runs v ok n
  case Private =>
    dsimp only
    go v.expr ok as e _
    quick
  all_goals quick

theorem View.check_runs (v : View p g s f) {n : graph.Node} (h : Written p n) :
    reports.validation.check_target g s f n ⦃ _ => True ⦄ := by
  have tail := answered_runs v h
  unfold reports.validation.check_target
  go outermost v 1024 n le_rfl h as head inside
  split
  · go reference_runs v.held inside as r ⟨_,good⟩
    have target := good.provider
    cases eq : r.open <;> rw [eq] at target <;> dsimp only
    case Provider i =>
      go builtin_runs v target as b _
      split
      · quick
      · exact tail
    all_goals exact tail
  · exact tail

end RustM4.Configured.SourceScheduledChecks
