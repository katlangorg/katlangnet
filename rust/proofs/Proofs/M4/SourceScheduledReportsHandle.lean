import Proofs.M4.SourceScheduledReportsShapes

/-! The walk of the formation reports. Every event of the rewritten program
is an event of the program before the rewrite. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via get_runs sub_runs add_runs iter_runs index_runs)
open SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites} {R : graph.Node → Prop}

theorem interrupted_runs (c : signature.Selection) (unit : Usize) :
    signature.Selection.impl.interrupted c unit ⦃ _ => True ⦄ := by
  unfold signature.Selection.impl.interrupted
  dsimp only
  split
  · unfold signature.Selection.turn
    refine via (fun _ => True) ?_ fun o _ => by quick
    dsimp only
    go get_runs _ _ as o _
    quick
  · quick

private theorem refused_runs (c : signature.Selection) (unit : Usize) :
    signature.Selection.refused c unit ⦃ _ => True ⦄ := by
  unfold signature.Selection.refused
  refine via (fun _ => True) ?_ fun ⟨i,last⟩ _ => ?_
  · unfold signature.Selection.range
    dsimp only
    go get_runs _ _ as o _
    quick
  · simp only [uncurry_apply_pair]
    split
    · quick
    · exact interrupted_runs c unit

private theorem lifting_runs (d : Desk g h p s f t u c r R) {n : graph.Node}
    (k : SourceChoosing.Kept h t R n) {first : scope.Index Usize} (ok : Aligned first)
    (o : reports.Reports) :
    reports.formation.Reports.lifting o ⟨p,c,r,first,⟨s,f,u⟩⟩ n ⦃ z => z.imports = o.imports ⦄ := by
  unfold reports.formation.Reports.lifting
  dsimp only
  go index_runs ok _ _ as q _
  cases q with
  | none => exact returns rfl rfl
  | some j =>
    dsimp only
    rw [(Admit.expr_iff ..).mpr (List.getElem?_eq_getElem (d.kept n k).1),bind_ok]
    unfold reports.formation.Reports.forwards
    dsimp only
    rw [fetch,bind_ok,deref_val]
    cases read : r.issues.val[j.val]? with
    | none => exact returns rfl rfl
    | some x =>
      have low := d.issues x (List.mem_of_getElem? read)
      dsimp only
      cases x.problem with
      | Family => exact noted _ _ _ _
      | Unsupplied e m =>
        dsimp only
        refine via (fun z : reports.Reports × Usize => z.1.imports = o.imports)
          (forwards_loop_runs d low _ j _ _ o _ _ rfl) fun ⟨z,rest⟩ same => ?_
        simp only [uncurry_apply_pair]
        split
        · go add_runs _ _ as y _
          go add_runs _ _ as w _
          exact returns rfl same
        · exact returns rfl same

private theorem lone_total (held : SourceScheduledSettlement.Held g f) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) : «structure».queries.Facts.lone f i ⦃ _ => True ⦄ := by
  unfold «structure».queries.Facts.lone
  go SourceScheduledSettlement.summary_runs held low as y _
  quick

theorem handle_runs (d : Desk g h p s f t u c r R) {e : completion.Event}
    (told : SourceChoosing.Told h t R e) {first : scope.Index Usize} (ok : Aligned first)
    {o : reports.Reports} (filed : Filed (units p) o.imports) :
    reports.formation.Formation.handle ⟨p,c,r,first,⟨s,f,u⟩⟩ e o
      ⦃ z => Filed (units p) z.imports ⦄ := by
  have quiet {m : Result reports.Reports} (run : m ⦃ z => z.imports = o.imports ⦄) :
      m ⦃ z => Filed (units p) z.imports ⦄ := by
    obtain ⟨z,run,same⟩ := finishes run
    exact returns run (same ▸ filed)
  have idle : (.ok o : Result reports.Reports) ⦃ z => Filed (units p) z.imports ⦄ :=
    returns rfl filed
  unfold reports.formation.Formation.handle
  cases e with
  | Enter x =>
    have low : x.body.val < p.bodies.val.length := d.count ▸ told
    dsimp only
    go import_runs .Rewrite low filed d.page.room as z good
    unfold reports.formation.Reports.clause
    go SourceChoosing.starts_runs (d.page.levels ▸ low) as q _
    cases q with
    | none => exact returns rfl good
    | some region =>
      obtain ⟨w,run,same⟩ := finishes (refusals_runs d.page (d.choice.refusing d.count.symm) z .Rewrite region)
      exact returns run (same ▸ good)
  | Signature i =>
    have low : i.val < p.bodies.val.length := d.count ▸ told
    dsimp only
    go d.page.level low as l _
    split
    · go refused_runs c _ as b _
      split
      · exact idle
      · exact quiet (signature_shape_runs d low o)
    · exact idle
  | Visit i n =>
    obtain ⟨_,_,tree⟩ := told
    exact quiet (lifting_runs d tree.kept ok o)
  | Slot i n =>
    obtain ⟨_,_,tree⟩ := told
    exact quiet (slot_runs d tree.kept first o)
  | Marker i =>
    have low : i.val < p.bodies.val.length := d.count ▸ told
    have inside : i.val < g.bodies.val.length := by
      rw [← d.ground.levels,d.page.levels]
      exact low
    dsimp only
    go lone_total d.held inside as y _
    cases y with
    | none => exact idle
    | some row =>
      dsimp only
      go fixed_receiver_runs d low row as b _
      split
      · go d.page.level low as l _
        go refused_runs c _ as b _
        split
        · exact idle
        · exact quiet (marked_runs d low o)
      · exact idle

/-- The bodies and rows that a stopped rewrite had reached. -/
structure Steady (q : reports.formation.Progress) : Prop where
  entered : Aligned q.entered
  pending : Aligned q.pending

theorem reached_runs {q : reports.formation.Progress} (ok : Steady q) (e : completion.Event) :
    reports.formation.Progress.reached q e ⦃ _ => True ⦄ := by
  unfold reports.formation.Progress.reached
  refine via (fun _ => True) (by unfold completion.Event.body; quick) fun i _ => ?_
  go index_runs ok.entered _ _ as o _
  dsimp only
  split
  · quick
  split
  · quick
  cases e <;> dsimp only <;> try quick
  all_goals
    go index_runs ok.pending _ _ as o _
    quick

theorem examined_runs (w : Page g p s) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    scope.deferred.Scopes.examined s i ⦃ _ => True ⦄ := by
  unfold scope.deferred.Scopes.examined
  go w.level low as l _
  quick

end RustM4.Configured.SourceScheduledReports
