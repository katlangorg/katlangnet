import Proofs.M4.SourceScheduledReportsLeaves

/-! The reports about inferred signatures and about lifted formulas, and the
case of every event of the walk. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via get_runs sub_runs add_runs iter_runs index_runs)
open SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites} {R : graph.Node → Prop}

private theorem supplies_loop_runs (word : graph.Name) (xs : List graph.Pattern) :
    ∀ it, Rest it xs → reports.formation.supplies_loop it word ⦃ _ => True ⦄ := by
  induction xs with
  | nil =>
    intro it rest
    rw [reports.formation.supplies_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons x xs ih =>
    intro it rest
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    have onward := ih next tail
    rw [reports.formation.supplies_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    cases x.kind <;> try exact onward
    dsimp only
    split
    · refine via (fun _ => True) (by quick) fun b _ => ?_
      split
      · quick
      · exact onward
    · exact onward

private theorem supplies_runs (d : Desk g h p s f t u c r R) {x : signature.seal.Demand}
    (low : x.patterns.val < h.patterns.val.length) (word : graph.Name) :
    reports.formation.supplies p x word ⦃ _ => True ⦄ := by
  have inside := low.trans_le d.patterns.length_le
  have read := List.getElem?_eq_getElem inside
  unfold reports.formation.supplies
  rw [show graph.Graph.items p x.patterns = .ok (alloc.vec.Vec.deref p.patterns.val[x.patterns.val]) by
    simp [graph.Graph.items,fetch,deref_val,read],bind_ok]
  refine via (fun it => Rest it (p.patterns.val[x.patterns.val]).val) ?_ fun it rest =>
    supplies_loop_runs word _ it rest
  refine returns (x := ⟨alloc.vec.Vec.deref p.patterns.val[x.patterns.val],0⟩) rfl ?_
  simpa only [deref_val] using rest_start (alloc.vec.Vec.deref p.patterns.val[x.patterns.val])

private theorem contributor_loop_runs (d : Desk g h p s f t u c r R) (word : graph.Name)
    {good : signature.seal.Demand → Prop} (xs : List signature.seal.Demand) :
    ∀ it found, Rest it xs → (∀ x ∈ xs, x.patterns.val < h.patterns.val.length ∧ good x) →
      (∀ x, found = some x → good x) →
      reports.formation.contributor_loop it p word found ⦃ o => ∀ x, o = some x → good x ⦄ := by
  induction xs with
  | nil =>
    intro it found rest _ old
    rw [reports.formation.contributor_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl old
  | cons x xs ih =>
    intro it found rest low old
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    have onward := fun found => ih next found tail fun y hit => low y (List.mem_cons_of_mem _ hit)
    rw [reports.formation.contributor_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · go supplies_runs d (low x List.mem_cons_self).1 word as b _
      split
      · exact onward _ fun y same => by cases same; exact (low _ List.mem_cons_self).2
      · exact onward _ old
    · exact onward _ old

/-- The reference that a violated rule is blamed on. -/
private theorem blame_runs (d : Desk g h p s f t u c r R) (k : signature.Key) (why : signature.Violation) :
    reports.formation.blame p c k why ⦃ o => ∀ n, o = some n → n.val < p.nodes.val.length ⦄ := by
  unfold reports.formation.blame
  dsimp only
  rw [fetch,bind_ok,deref_val]
  cases plan : c.plans.val[k.val]? with
  | none => exact returns rfl (by simp)
  | some x =>
    have low := d.choice.plans x (List.mem_of_getElem? plan)
    have first : (do
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice signature.seal.Demand)
          (alloc.vec.Vec.deref x.dependencies) 0#usize
        match o with
        | none => ok none
        | some d => ok (some d.reference)) ⦃ (o : Option graph.Node) => ∀ n, o = some n →
          n.val < p.nodes.val.length ⦄ := by
      rw [fetch,bind_ok,deref_val]
      cases read : x.dependencies.val[(0#usize : Usize).val]? with
      | none => exact returns rfl (by simp)
      | some y =>
        refine returns rfl fun n same => ?_
        cases same
        exact (low y (List.mem_of_getElem? read)).1.trans_le d.nodes.length_le
    cases why with
    | Singleton => exact first
    | Repeated n => exact first
    | Multiple one two =>
      dsimp only
      refine via (fun o => ∀ y, o = some y → y.reference.val < p.nodes.val.length) ?_ fun o ok => ?_
      · unfold reports.formation.contributor
        dsimp only
        go iter_runs x.dependencies as it rest
        exact contributor_loop_runs d two _ it none rest
          (fun y hit => ⟨(low y hit).2,(low y hit).1.trans_le d.nodes.length_le⟩) (by simp)
      cases o with
      | none => exact first
      | some y =>
        refine returns rfl fun n same => ?_
        cases same
        exact ok y rfl

private theorem answer_runs (k : signature.Key) :
    signature.Selection.answer c k ⦃ _ => True ⦄ := by
  unfold signature.Selection.answer
  dsimp only
  go get_runs _ _ as o _
  quick

theorem signature_shape_runs (d : Desk g h p s f t u c r R) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (o : reports.Reports) :
    reports.formation.Reports.signature_shape o p c i ⦃ z => z.imports = o.imports ⦄ := by
  unfold reports.formation.Reports.signature_shape
  go key_low d low as q _
  cases q with
  | none => exact returns rfl rfl
  | some k =>
    dsimp only
    go answer_runs k as q _
    cases q with
    | none => exact returns rfl rfl
    | some answer =>
      dsimp only
      cases answer.violation with
      | none => exact returns rfl rfl
      | some why =>
        dsimp only
        go blame_runs d k why as q inside
        refine via (fun _ => True) ?_ fun site _ => noted _ _ _ _
        cases q with
        | none => quick
        | some n =>
          dsimp only
          rw [(Admit.expr_iff ..).mpr (List.getElem?_eq_getElem (inside n rfl)),bind_ok]
          quick

theorem forwards_loop_runs (d : Desk g h p s f t u c r R) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (site : Option graph.Site) (j last : Usize) :
    ∀ (k : Nat) (o : reports.Reports) (left at_ : Usize), last.val - at_.val = k →
      reports.formation.Reports.forwards_loop o r.applications r.complete r.stopped r.issues r.omissions
        r.ordinary r.lifted r.arranged r.calls r.bundles s site j i last left at_
        ⦃ (q : reports.Reports × Usize) => q.1.imports = o.imports ⦄ := by
  have inside : i.val < g.bodies.val.length := by
    rw [← d.ground.levels,d.page.levels]
    exact low
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro o left at_ size
    rw [reports.formation.Reports.forwards_loop.eq_def]
    split
    case isFalse => exact returns rfl rfl
    split
    case isFalse => exact returns rfl rfl
    next more =>
    dsimp only
    split
    case isFalse => exact returns rfl rfl
    refine via (fun _ => True) ?_ fun q _ => ?_
    · unfold rewrite.forward.Rewrites.omission
      dsimp only
      go get_runs _ _ as q _
      cases q with
      | none => quick
      | some v =>
        dsimp only
        cases v.unless with
        | none => quick
        | some n =>
          dsimp only
          go SourceScheduledSettlement.binding_runs d.ground inside n as b _
          quick
    refine via (fun z : reports.Reports × Usize => z.1.imports = o.imports) ?_ fun ⟨z,rest⟩ same => ?_
    · split
      · go noted _ _ _ _ as z same
        go sub_runs _ _ as y _
        exact returns rfl same
      · exact returns rfl rfl
    simp only [uncurry_apply_pair]
    go add_runs _ _ as y next
    have less : at_.val < last.val := more
    have top : last.val ≤ Usize.max := by have := last.hBounds; scalar_tac
    have one : (1#usize : Usize).val = 1 := rfl
    have step : y.val = at_.val + 1 := by
      rw [next,RustM3.add_val _ _ (by omega),one]
    obtain ⟨w,run,kept⟩ := finishes (ih (last.val - y.val) (by omega) z rest y rfl)
    exact returns run (kept.trans same)

end RustM4.Configured.SourceScheduledReports
