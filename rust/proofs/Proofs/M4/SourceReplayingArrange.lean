import Proofs.M4.SourceChoosingTour
import Proofs.M4.SourceReplayingBounds
import Proofs.M4.SourceReplayingFlat
import Proofs.M4.SourceReplayingTables

/-! The argument lists that many open bodies share. One walk over the completed
program collects them. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}
  {D : graph.Instance → Nat} {T M N : Nat} {c : signature.Selection} {i : graph.Instance} {l : graph.Patterns}

private theorem mode_loop (n : graph.Name) : ∀ (xs : List graph.Pattern) (z : walk.PatternWalk) (o : Option graph.Mode),
    Patterns.Ready g z xs → signature.bundles.mode_loop g n o z ⦃ _o => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro z o ready
    obtain ⟨d,next,rest⟩ := Patterns.advance ready
    rw [signature.bundles.mode_loop.eq_def,next,bind_ok]
    exact returns rfl trivial
  | cons p xs ih =>
    intro z o ready
    obtain ⟨d,next,rest⟩ := Patterns.advance ready
    rw [signature.bundles.mode_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,List.head?_cons]
    cases p.kind with
    | Bind b =>
      dsimp only
      split
      · split <;> exact ih d _ rest
      · exact ih d o rest
    | _ => exact ih d o rest

/-- How a list binds a name. -/
theorem mode_runs (lists : Lists g) (low : l.val < g.patterns.val.length) (n : graph.Name) :
    signature.bundles.mode g l n ⦃ _o => True ⦄ := by
  obtain ⟨v,read⟩ : ∃ v, g.patterns.val[l.val]? = some v := ⟨_,List.getElem?_eq_getElem low⟩
  obtain ⟨xs,all⟩ := lists v (List.mem_of_getElem? read)
  obtain ⟨z,run,ready⟩ := Patterns.start read all
  unfold signature.bundles.mode
  rw [run,bind_ok]
  exact mode_loop n xs z none ready

/-- Whether a body binds a name to one ordinary value. -/
theorem ordinary_runs (w : World g s f t R) (lists : Lists g) (own : l.val < g.patterns.val.length)
    (low : i.val < g.bodies.val.length) (n : graph.Name) :
    signature.bundles.ordinary g s l i n ⦃ _b => True ⦄ := by
  unfold signature.bundles.ordinary
  refine WP.spec_bind (mode_runs lists own n) ?_
  intro o _
  cases o with
  | some k => cases k <;> simp only [bind_ok] <;> exact returns rfl trivial
  | none =>
    dsimp only
    refine WP.spec_bind (select_low w low n) ?_
    intro o _
    cases o with
    | none => exact returns rfl trivial
    | some d =>
      cases d with
      | Property a m => exact returns rfl trivial
      | Parameter a b =>
        dsimp only
        cases b.capture.mode <;> simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false] <;> exact returns rfl trivial

private theorem form_loop (w : World g s f t R) (lists : Lists g) {plan : signature.seal.Plan}
    (own : plan.parameters.val < g.patterns.val.length) (low : i.val < g.bodies.val.length) :
    ∀ (xs : List graph.Pattern) (z : walk.PatternWalk) (key : catalog.Key) (seen : scope.Index Unit),
      Patterns.Ready g z xs → Aligned seen → seen.entries.val.length + xs.length < Usize.max →
      key.symbols.val.length + xs.length ≤ Usize.max →
      katlang_kernel.signature.bundles.Selection.form_loop g s i plan key seen z ⦃ p _k => p = plan ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro z key seen ready _ _ _
    obtain ⟨d,next,rest⟩ := Patterns.advance ready
    rw [katlang_kernel.signature.bundles.Selection.form_loop.eq_def,next,bind_ok]
    exact returns rfl rfl
  | cons p xs ih =>
    intro z key seen ready table room wide
    simp only [List.length_cons] at room wide
    obtain ⟨d,next,rest⟩ := Patterns.advance ready
    have same := ih d key seen rest table (by omega) (by omega)
    rw [katlang_kernel.signature.bundles.Selection.form_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,List.head?_cons]
    cases p.kind with
    | Bind b =>
      dsimp only
      refine WP.spec_bind (Pₘ := fun _ => True) (by cases b.mode <;> exact returns rfl trivial) ?_
      intro b1 _
      split
      · refine WP.spec_bind (ordinary_runs w lists own low b.name) ?_
        intro b2 _
        split
        · refine WP.spec_bind (noted table b.name 0#usize () (by omega)) ?_
          rintro ⟨b3,seen1⟩ ⟨table1,more⟩
          simp only [uncurry_apply_pair]
          have again := ih d key seen1 rest table1 (by omega) (by omega)
          split
          · obtain ⟨v,push,eq⟩ := RustM2.push key.symbols b.name (by omega)
            rw [push,bind_ok]
            exact ih d {key with symbols := v} seen1 rest table1 (by omega) (by simp only [eq,List.length_append,List.length_cons,List.length_nil]; omega)
          · exact again
        · exact same
      · exact same
    | _ => exact same

/-- The key of an argument list in one body. -/
theorem form_runs (w : World g s f t R) (shelf : Shelf g M N) (small : M + 2 ≤ Usize.max) (good : Good g c)
    (plans : ∀ x ∈ c.plans.val, x.parameters.val < g.patterns.val.length) (forms : Aligned c.forms)
    (low : i.val < g.bodies.val.length) (here : l.val < g.patterns.val.length) :
    katlang_kernel.signature.bundles.Selection.form c g s i l ⦃ _o => True ⦄ := by
  have lists : Lists g := fun v mem => by obtain ⟨xs,walk,_⟩ := shelf.finite v mem; exact ⟨xs,walk⟩
  unfold katlang_kernel.signature.bundles.Selection.form
  refine WP.spec_bind (key_fit good.system low) ?_
  intro o _
  cases o with
  | none => exact returns rfl trivial
  | some k =>
    simp only [deref_val,fetch,bind_ok]
    cases read : c.plans.val[k.val]? with
    | none => exact returns rfl trivial
    | some plan =>
      have own := plans plan (List.mem_of_getElem? read)
      dsimp only
      have part : signature.bundles.Selection.composed c l ⦃ _o => True ⦄ := by
        unfold signature.bundles.Selection.composed
        refine WP.spec_bind (looked forms l 0#usize) ?_
        intro o _
        repeat' split
        all_goals exact returns rfl trivial
      refine WP.spec_bind part ?_
      intro o _
      cases o with
      | none => exact returns rfl trivial
      | some q =>
        dsimp only
        obtain ⟨v,read'⟩ : ∃ v, g.patterns.val[l.val]? = some v := ⟨_,List.getElem?_eq_getElem here⟩
        obtain ⟨xs,all,few⟩ := shelf.finite v (List.mem_of_getElem? read')
        obtain ⟨z,run,ready⟩ := Patterns.start read' all
        have pair : scope.pair 0#usize l ⦃ k => k.symbols.val.length = 2 ⦄ := by
          unfold scope.pair
          obtain ⟨a,one,ea⟩ := RustM2.push (alloc.vec.Vec.new Usize) 0#usize (by simp; omega)
          obtain ⟨b,two,eb⟩ := RustM2.push a l (by rw [ea]; simp; omega)
          simp only [catalog.Key.new,bind_ok,one,two]
          exact returns rfl (by simp [eb,ea])
        refine WP.spec_bind pair ?_
        intro key size
        obtain ⟨seen,fresh,table,empty,_⟩ := Ownership.empty Unit
        rw [fresh,bind_ok,run,bind_ok]
        refine WP.spec_bind (form_loop w lists own low xs z key seen ready table
          (by rw [empty]; simp only [List.length_nil]; omega) (by omega)) ?_
        rintro ⟨plan1,key1⟩ same
        simp only [uncurry_apply_pair] at same ⊢
        refine WP.spec_bind (looked forms plan1.parameters 0#usize) ?_
        intro o _
        repeat' split
        all_goals exact returns rfl trivial

private theorem arrange_loop (w : World g s f t R) (walk : Furnished g s t R D T) (big : T + 1 < Usize.max)
    (shelf : Shelf g M N) (small : M + 2 ≤ Usize.max) (good : Good g c)
    (plans : ∀ x ∈ c.plans.val, x.parameters.val < g.patterns.val.length) (forms : Aligned c.forms)
    (asked : ∀ u ∈ c.system.uses.val, ∀ d, u.demand = some d → d.patterns.val < g.patterns.val.length) :
    ∀ (q : Nat) (k : completion.Completion) (xs : List graph.Instance) (m : budget.Meter)
      (table : catalog.Table Bool) (seen : scope.Index Unit), Tour g s t R D T k xs q → q ≤ 1 + T →
      Filled table (fun _ _ => True) (1+T-q) → Aligned seen → seen.entries.val.length ≤ 1+T-q →
      katlang_kernel.signature.bundles.Selection.arrange_loop t c g s m table seen k
        ⦃ d u b => d = c ∧ Later m u ∧ Filled b (fun _ _ => True) (1+T) ⦄ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro k xs m table seen tour less table' known few
    rw [katlang_kernel.signature.bundles.Selection.arrange_loop.eq_def]
    step with next_runs (s := s) walk (by omega) tour (by omega) as ⟨e,z,goes⟩
    have ends : Filled table (fun _ _ => True) (1+T) := table'.mono (fun _ _ x => x) (by omega)
    rcases goes with rfl | ⟨told,ys,r,tour',down,_⟩
    · exact returns rfl ⟨rfl,.refl _,ends⟩
    cases e with
    | none => exact returns rfl ⟨rfl,.refl _,ends⟩
    | some e =>
      dsimp only
      refine WP.spec_bind (SourceChoosing.read_runs m 1#usize) ?_
      rintro ⟨b,m1⟩ ⟨later,_⟩
      simp only [uncurry_apply_pair] at later ⊢
      have again : ∀ (table1 : catalog.Table Bool) (seen1 : scope.Index Unit),
          Filled table1 (fun _ _ => True) (1+T-r) → Aligned seen1 → seen1.entries.val.length ≤ 1+T-r →
          katlang_kernel.signature.bundles.Selection.arrange_loop t c g s m1 table1 seen1 z
            ⦃ d u b => d = c ∧ Later m u ∧ Filled b (fun _ _ => True) (1+T) ⦄ := by
        intro table1 seen1 a1 a2 a3
        refine WP.spec_mono (ih r down z ys m1 table1 seen1 tour' (by omega) a1 a2 a3) ?_
        rintro ⟨d,u,b⟩ ⟨same,more,full⟩
        exact ⟨same,later.trans more,full⟩
      have stay := again table seen (table'.mono (fun _ _ x => x) (by omega)) known (by omega)
      split
      · cases e with
        | Visit i n =>
          obtain ⟨low,_,tree⟩ := told _ rfl
          dsimp only
          have level : ∃ l, s.levels.val[i.val]? = some l := ⟨_,List.getElem?_eq_getElem (by rw [w.levels]; exact low)⟩
          obtain ⟨l,level⟩ := level
          rw [(SourceScheduledTables.level_iff _).mpr level,bind_ok]
          refine WP.spec_bind (refused_runs c l.region) ?_
          intro b _
          split
          · exact stay
          obtain ⟨u,use⟩ : ∃ u, c.system.uses.val[n.val]? = some u :=
            ⟨_,List.getElem?_eq_getElem (by rw [good.system.uses]; exact tree.kept.1)⟩
          have run : signature.System.usage c.system n = .ok u := by
            simp [signature.System.usage,fetch,deref_val,use]
          rw [run,bind_ok]
          cases ask : u.demand with
          | none => exact stay
          | some d =>
            have here := asked u (List.mem_of_getElem? use) d ask
            dsimp only
            refine WP.spec_bind (noted known i d.patterns () (by omega)) ?_
            rintro ⟨b2,seen1⟩ ⟨known1,few1⟩
            simp only [uncurry_apply_pair]
            split
            · refine WP.spec_bind (form_runs w shelf small good plans forms low here) ?_
              intro o _
              cases o with
              | none => exact again table seen1 (table'.mono (fun _ _ x => x) (by omega)) known1 (by omega)
              | some p =>
                obtain ⟨key,divided⟩ := p
                dsimp only
                refine WP.spec_bind (table'.noted key (x := divided) trivial (by omega)) ?_
                rintro table1 ⟨full,_⟩
                exact again table1 seen1 (full.mono (fun _ _ x => x) (by omega)) known1 (by omega)
            · exact again table seen1 (table'.mono (fun _ _ x => x) (by omega)) known1 (by omega)
        | _ => exact stay
      · exact stay

/-- The bundles of the completed program. -/
theorem arrange_runs (w : World g s f t R) (walk : Furnished g s t R D T) (big : T + 1 < Usize.max)
    (first : ∀ i, s.order.val[0]? = some i → i.val < g.bodies.val.length)
    (shelf : Shelf g M N) (small : M + 2 ≤ Usize.max) (good : Good g c)
    (plans : ∀ x ∈ c.plans.val, x.parameters.val < g.patterns.val.length) (forms : Aligned c.forms)
    (asked : ∀ u ∈ c.system.uses.val, ∀ d, u.demand = some d → d.patterns.val < g.patterns.val.length)
    (m : budget.Meter) :
    katlang_kernel.signature.bundles.Selection.arrange c g s t m ⦃ d u => d = {c with bundles := d.bundles} ∧
      Later m u ∧ Filled d.bundles (fun _ _ => True) (1+T) ⦄ := by
  unfold katlang_kernel.signature.bundles.Selection.arrange
  refine WP.spec_bind (Filled.fresh Bool (fun _ _ => True)) ?_
  intro table table'
  obtain ⟨seen,fresh,known,empty,_⟩ := Ownership.empty Unit
  rw [fresh,bind_ok]
  refine WP.spec_bind (tour_starts (g := g) (t := t) (R := R) (D := D) (T := T) first) ?_
  intro k tour
  refine WP.spec_bind (arrange_loop w walk big shelf small good plans forms asked (1+T) k [] m table seen tour
    (le_refl _) (table'.mono (fun _ _ x => x) (by omega)) known (by rw [empty]; simp)) ?_
  rintro ⟨d,u,b⟩ ⟨rfl,later,full⟩
  simp only [uncurry_apply_pair]
  exact returns rfl ⟨rfl,later,full⟩

end RustM4.Configured.SourceReplaying
