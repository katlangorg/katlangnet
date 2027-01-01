import Proofs.M4.SourceScheduledReportsProgress

/-! The formation reports. They walk over the rewritten program, and every
event is an event of the program before the rewrite. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via index_runs)
open SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites} {R : graph.Node → Prop} {D : graph.Instance → Nat}
  {T : Nat}

private theorem told_body {e : completion.Event} (told : SourceChoosing.Told h t R e) :
    completion.Event.body e ⦃ i => i.val < h.bodies.val.length ⦄ := by
  unfold completion.Event.body
  cases e <;> first | exact returns rfl told | exact returns rfl told.1

theorem walk_runs (d : Desk g h p s f t u c r R) (w : Twin h p s t u)
    (full : SourceChoosing.Furnished h s t R D T) (big : T < Usize.max) {first : scope.Index Usize}
    (ok : Aligned first) {progress : Option reports.formation.Progress}
    (steady : ∀ q, progress = some q → Steady q) : ∀ (q : Nat) (k : completion.Completion)
      (xs : List graph.Instance) (o : reports.Reports), SourceChoosing.Tour h s t R D T k xs q →
      q < Usize.max → Filed (units p) o.imports →
      reports.formation.Reports.rewrite_loop1 u o p c s r.applications r.complete r.stopped r.issues
        r.omissions r.ordinary r.lifted r.arranged r.calls r.bundles f first progress k
        ⦃ z => Filed (units p) z.imports ⦄ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro k xs o tour room filed
    rw [reports.formation.Reports.rewrite_loop1.eq_def,w.next full big q k xs tour room]
    refine via _ (SourceChoosing.next_runs full big tour room) fun ⟨e,z⟩ goes => ?_
    simp only [uncurry_apply_pair]
    rcases goes with rfl | ⟨told,ys,q',tour',less,_⟩
    · exact returns rfl filed
    have again : ∀ o' : reports.Reports, Filed (units p) o'.imports →
        reports.formation.Reports.rewrite_loop1 u o' p c s r.applications r.complete r.stopped r.issues
          r.omissions r.ordinary r.lifted r.arranged r.calls r.bundles f first progress z
          ⦃ z => Filed (units p) z.imports ⦄ := fun o' good => ih q' less z ys o' tour' (by omega) good
    cases e with
    | none => exact returns rfl filed
    | some e =>
      have known := told e rfl
      -- The tail that all events share.
      have tail : WP.spec (do
          let i ← completion.Event.body e
          let b ← scope.deferred.Scopes.examined s i
          if b then
            reports.formation.Reports.rewrite_loop1 u o p c s r.applications r.complete r.stopped r.issues
              r.omissions r.ordinary r.lifted r.arranged r.calls r.bundles f first progress z
          else do
            let o' ← reports.formation.Formation.handle ⟨p,c,r,first,⟨s,f,u⟩⟩ e o
            reports.formation.Reports.rewrite_loop1 u o' p c s r.applications r.complete r.stopped r.issues
              r.omissions r.ordinary r.lifted r.arranged r.calls r.bundles f first progress z)
          (fun z => Filed (units p) z.imports) := by
        refine via _ (told_body known) fun i low => ?_
        refine via _ (examined_runs d.page (d.count ▸ low)) fun b _ => ?_
        split
        · exact again o filed
        · exact via _ (handle_runs d known ok filed) fun o' good => again o' good
      dsimp only
      refine via _ (told_body known) fun i low => ?_
      refine via _ (d.page.level (d.count ▸ low)) fun l _ => ?_
      refine via _ (interrupted_runs c l.region) fun b _ => ?_
      split
      · exact returns rfl filed
      refine via (fun x : completion.Completion × Bool => x.1 = z) ?_ fun ⟨z',b⟩ same => ?_
      · cases progress with
        | none => exact returns rfl rfl
        | some pr =>
          dsimp only
          refine via _ (reached_runs (steady pr rfl) e) fun b _ => ?_
          refine via (fun _ : Bool => True) (by quick) fun b _ => ?_
          exact returns rfl rfl
      cases same
      simp only [uncurry_apply_pair]
      split
      · exact returns rfl filed
      cases e with
      | Enter x =>
        cases progress with
        | none => exact tail
        | some pr =>
          dsimp only
          refine via _ (index_runs (steady pr rfl).entered x.body 0#usize) fun y _ => ?_
          split
          · exact via _ (import_runs .Rewrite (d.count ▸ known) filed d.page.room) fun o' good => again o' good
          · exact tail
      | Signature i => exact tail
      | Visit i n => exact tail
      | Slot i n => exact tail
      | Marker i => exact tail

/-- The formation reports return from every state of the reports with room. -/
theorem reports_runs (v : Sight g p s f) (d : Desk g h p s f t u c r R) (w : Twin h p s t u)
    (full : SourceChoosing.Furnished h s t R D T) (big : T + 1 < Usize.max)
    (faults : ∀ x ∈ r.issues.val, ∀ n, reports.formation.fault_node x.problem = .ok n →
      n.val < u.places.val.length ∧ ∀ y i, u.places.val[n.val]? = some y → y.origin = .Written i →
        SourceScheduledSettlement.Written g i) {o : reports.Reports} (filed : Filed (units p) o.imports) :
    reports.formation.Reports.rewrite o p c s r f u ⦃ z => Filed (units p) z.imports ⦄ := by
  obtain ⟨b,new,good,none,_⟩ := Ownership.empty Usize
  unfold reports.formation.Reports.rewrite
  rw [new,bind_ok]
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine via _ (faults_runs v d.page r.issues.val _ b (by simp [Rest]) (by simp) good
    (by simp [none]) fun x hit => ⟨d.issues x hit,faults x hit⟩) fun first ok => ?_
  refine via (fun x : Option (graph.Instance × Option Usize) × Option reports.formation.Progress =>
    x.1 = r.stopped ∧ ∀ q, x.2 = some q → Steady q) ?_ fun ⟨a,progress⟩ hit => ?_
  · cases stop : r.stopped with
    | none => exact returns rfl ⟨rfl,by simp⟩
    | some x =>
      obtain ⟨i,j⟩ := x
      dsimp only
      have few : h.bodies.val.length < Usize.max := by have := d.page.small; rw [d.count] at this; omega
      refine via _ (before_runs d.choice few i j) fun q ok => ?_
      exact returns rfl ⟨rfl,fun q' same => by cases same; exact ok⟩
  obtain ⟨same,steady⟩ := hit
  cases same
  simp only [uncurry_apply_pair]
  refine via _ (SourceChoosing.tour_starts (g := h) (s := s) (t := t) (R := R) (D := D) (T := T)
    fun i read => d.count ▸ d.page.order i (List.mem_of_getElem? read))
    fun k tour => ?_
  exact walk_runs d w full (by omega) ok steady _ k [] o tour (by omega) filed

end RustM4.Configured.SourceScheduledReports
