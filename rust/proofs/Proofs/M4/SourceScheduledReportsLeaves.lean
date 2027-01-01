import Proofs.M4.SourceScheduledReportsGrown

/-! The reports about one event of the walk over the rewritten program. Each
of them notes problems only, so the table of imports stays as it is. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via Ground Held get_runs sub_runs add_runs iter_runs index_runs)
open SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- What the reports of the formation read. -/
structure Desk (g h p : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t u : overlay.Map)
    (c : signature.Selection) (r : rewrite.Rewrites) (R : graph.Node → Prop) : Prop where
  page : Page g p s
  ground : Ground g s 302
  held : Held g f
  choice : Choice h c
  count : p.bodies.val.length = h.bodies.val.length
  members : p.members = h.members
  nodes : h.nodes.val <+: p.nodes.val
  patterns : h.patterns.val <+: p.patterns.val
  world : SourceChoosing.World p s f u R
  kept : ∀ n, SourceChoosing.Kept h t R n → SourceChoosing.Kept p u R n
  issues : ∀ x ∈ r.issues.val, x.owner.val < p.bodies.val.length

variable {g h p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites} {R : graph.Node → Prop}

private theorem equation {k : signature.Key} (low : k.val < c.system.equations.val.length) :
    signature.System.equation c.system k ⦃ _ => True ⦄ := by
  unfold signature.System.equation
  dsimp only
  rw [fetch,bind_ok,deref_val,List.getElem?_eq_getElem low]
  exact returns rfl trivial

theorem key_low (d : Desk g h p s f t u c r R) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    signature.System.key c.system i ⦃ o => ∀ k, o = some k → k.val < c.system.equations.val.length ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, c.system.signatures.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem (by rw [d.choice.signatures,← d.count]; exact low)⟩
  unfold signature.System.key
  refine via (fun x => x ∈ c.system.signatures.val) ?_ fun x mem => ?_
  · exact returns (x := x) (by simp [signature.System.signature,fetch,deref_val,read])
      (List.mem_of_getElem? read)
  split
  · split
    · exact returns rfl fun k same => by cases same; exact d.choice.known _ mem
    · exact returns rfl (by simp)
  · exact returns rfl (by simp)
  · exact returns rfl (by simp)

private theorem usage (d : Desk g h p s f t u c r R) {n : graph.Node}
    (low : n.val < h.nodes.val.length) :
    signature.System.usage c.system n ⦃ x => x ∈ c.system.uses.val ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, c.system.uses.val[n.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem (by rw [d.choice.uses]; exact low)⟩
  exact returns (x := x) (by simp [signature.System.usage,fetch,deref_val,read])
    (List.mem_of_getElem? read)

/-- Whether a marked declaration only names another callable. -/
theorem alias_runs (d : Desk g h p s f t u c r R) {m : graph.Member}
    (low : m.val < p.members.val.length) :
    reports.formation.alias p c m ⦃ _ => True ⦄ := by
  unfold reports.formation.alias
  go SourceChoosing.property_low d.world low as q inside
  go SourceChoosing.body_low d.world inside as a _
  cases a.kind <;> try quick
  dsimp only
  go key_low d inside as o known
  cases o with
  | none => quick
  | some k =>
    dsimp only
    go equation (known k rfl) as e _
    quick

private theorem callee (d : Desk g h p s f t u c r R) {n : graph.Node}
    (low : n.val < h.nodes.val.length) : (do
      let x ← signature.System.usage c.system n
      match x.callee with
      | none => ok false
      | some endpoint =>
        let a ← graph.Graph.body p endpoint
        match a.kind with
        | .Inferred => ok false
        | .Written => ok false
        | .Branch => ok false
        | .Family => ok false
        | .Alias _ _ b => if b then ok true else ok false
        | .Native _ => ok false) ⦃ _ => True ⦄ := by
  go usage d low as x mem
  cases known : x.callee with
  | none => quick
  | some j =>
    dsimp only
    go SourceChoosing.body_low d.world (d.count ▸ d.choice.callees x mem j known) as a _
    quick

private theorem refuse_marker_runs (d : Desk g h p s f t u c r R) {n : graph.Node}
    (k : SourceChoosing.Kept h t R n) (first : scope.Index Usize) :
    reports.formation.Formation.refuse_marker ⟨p,c,r,first,⟨s,f,u⟩⟩ n ⦃ _ => True ⦄ := by
  have quiet := callee d k.1
  unfold reports.formation.Formation.refuse_marker
  dsimp only
  go SourceChoosing.member_ref (r := ⟨s,f,u⟩) d.world (d.kept n k) as o low
  cases o with
  | none => exact quiet
  | some m =>
    dsimp only
    have read := List.getElem?_eq_getElem (low m rfl)
    rw [(Admit.property_iff ..).mpr read,bind_ok]
    split
    · go alias_runs d (low m rfl) as q _
      split
      · quick
      · exact quiet
    · exact quiet

theorem fixed_receiver_runs (d : Desk g h p s f t u c r R) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (n : graph.Node) :
    scope.deferred.Scopes.fixed_receiver s i n ⦃ _ => True ⦄ := by
  unfold scope.deferred.Scopes.fixed_receiver
  go d.page.level low as l _
  split
  · unfold scope.deferred.Scopes.reads_module
    dsimp only
    go get_runs _ _ as o _
    refine via (fun _ => True) (by quick) fun b _ => by quick
  · quick

private theorem fixed_read_runs (d : Desk g h p s f t u c r R) {n : graph.Node}
    (k : SourceChoosing.Kept h t R n) (first : scope.Index Usize) :
    reports.formation.Formation.fixed_read ⟨p,c,r,first,⟨s,f,u⟩⟩ n ⦃ _ => True ⦄ := by
  unfold reports.formation.Formation.fixed_read
  dsimp only
  go SourceChoosing.source_runs (d.kept n k) as o _
  cases o with
  | none => quick
  | some raw =>
    dsimp only
    go SourceChoosing.site_low d.world raw as x low
    cases x with
    | none => quick
    | some site => exact fixed_receiver_runs d (low site rfl) raw

theorem slot_runs (d : Desk g h p s f t u c r R) {n : graph.Node}
    (k : SourceChoosing.Kept h t R n) (first : scope.Index Usize) (o : reports.Reports) :
    reports.formation.Reports.slot o ⟨p,c,r,first,⟨s,f,u⟩⟩ n ⦃ z => z.imports = o.imports ⦄ := by
  unfold reports.formation.Reports.slot
  dsimp only
  go usage d k.1 as x mem
  split
  case isFalse => exact returns rfl rfl
  cases mark : x.marker with
  | none => exact returns rfl rfl
  | some m =>
    dsimp only
    go fixed_read_runs d k first as b _
    split
    case isFalse => exact returns rfl rfl
    go alias_runs d (d.members ▸ d.choice.markers x mem m mark) as q _
    split
    case isFalse => exact returns rfl rfl
    go refuse_marker_runs d k first as b _
    split
    · exact returns rfl rfl
    rw [(Admit.expr_iff ..).mpr (List.getElem?_eq_getElem (d.kept n k).1),bind_ok]
    exact noted _ _ _ _

theorem marked_runs (d : Desk g h p s f t u c r R) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (o : reports.Reports) :
    reports.formation.Reports.marked o p c s i ⦃ z => z.imports = o.imports ⦄ := by
  unfold reports.formation.Reports.marked
  go d.page.level low as l ⟨_,seat⟩
  cases way : l.ingress with
  | none => exact returns rfl rfl
  | some x =>
    rw [way] at seat
    cases x with
    | Member m =>
      dsimp only
      have inside : m.val < p.members.val.length := d.page.members ▸ seat
      rw [(Admit.property_iff ..).mpr (List.getElem?_eq_getElem inside),bind_ok]
      cases (p.members.val[m.val]).marker with
      | none => exact returns rfl rfl
      | some _ =>
        dsimp only
        go alias_runs d inside as q _
        cases q with
        | none => exact returns rfl rfl
        | some why => exact noted _ _ _ _
    | _ => exact returns rfl rfl

end RustM4.Configured.SourceScheduledReports
