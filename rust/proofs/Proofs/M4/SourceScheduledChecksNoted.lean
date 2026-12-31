import Proofs.M4.SourceScheduledChecksTargeting

/-! The three rounds over the entered bodies. A report always records,
because it drops a notice when its list is full. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

theorem error_runs (r : reports.Reports) (phase : reports.Phase) (site : Option graph.Site)
    (why : reports.Reason) : reports.Reports.error r phase site why ⦃ _ => True ⦄ := by
  unfold reports.Reports.error reports.Reports.record
  simp only [bind_ok,↓reduceIte,lift]
  split
  · next room =>
    obtain ⟨w,put,_⟩ := RustM2.push r.prefix
      ({ phase, site, reason := why, severity := .Error } : reports.Notice)
      (by have := r.available.hBounds; scalar_tac)
    rw [put,bind_ok]
    quick
  · quick

private theorem invalid_runs (r : reports.Reports) (site : graph.Site)
    (why : reports.validation.Problem) :
    reports.validation.Reports.invalid r site why ⦃ _ => True ⦄ := error_runs _ _ _ _

theorem slice_runs {α : Type} (xs : Slice α) :
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter xs
      ⦃ it => Rest it xs.val ⦄ := returns (x := ⟨xs,0⟩) rfl (rest_start xs)

private theorem arms_loop (m : graph.Member) (owner : graph.Instance) (o : Option graph.Site) :
    ∀ (xs : List graph.Arm) it r, Rest it xs →
      reports.validation.Reports.collision_loop it r m owner o ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r rest
    rw [reports.validation.Reports.collision_loop.eq_def,exhausted rest,bind_ok]
    quick
  | cons x xs ih =>
    intro it r rest
    obtain ⟨jt,get,later⟩ := more rest
    rw [reports.validation.Reports.collision_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    split
    · exact ih jt r later
    · go invalid_runs _ _ _ as r1 _
      exact ih jt r1 later

private theorem collision_runs (v : View p g s f) (r : reports.Reports) {m : graph.Member}
    (low : m.val < p.members.val.length) (owner : graph.Instance) (b : scope.Binding) :
    reports.validation.Reports.collision r g m owner b ⦃ _ => True ⦄ := by
  unfold reports.validation.Reports.collision
  go v.property low as q ⟨inside,_⟩
  go v.body inside as a _
  refine via (fun _ => True) (by quick) fun b1 _ => ?_
  split
  · refine via (fun _ => True) (by unfold graph.Site.in_document; quick) fun x _ => ?_
    obtain ⟨o,b2⟩ := x
    rw [uncurry_apply_pair]
    split
    · dsimp only
      go iter_runs a.arms as it rest
      exact arms_loop _ _ _ _ it r rest
    · split
      · quick
      · exact invalid_runs _ _ _
  · split
    · quick
    · exact invalid_runs _ _ _

private theorem colliding_loop (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) : ∀ (xs : List graph.Member) it r, Rest it xs →
      (∀ m ∈ xs, m.val < p.members.val.length) →
      reports.validation.Reports.colliding_loop it r g s i ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r rest _
    rw [reports.validation.Reports.colliding_loop.eq_def,exhausted rest,bind_ok]
    quick
  | cons m xs ih =>
    intro it r rest all
    obtain ⟨jt,get,later⟩ := more rest
    have here := all m List.mem_cons_self
    have rest := fun x hit => all x (List.mem_cons_of_mem _ hit)
    rw [reports.validation.Reports.colliding_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go v.property here as q _
    go v.conflicting_runs low q.name as o _
    cases o with
    | none => exact ih jt r later rest
    | some x =>
      obtain ⟨owner,b⟩ := x
      dsimp only
      rw [uncurry_apply_pair]
      go collision_runs v r here owner b as r1 _
      exact ih jt r1 later rest

private theorem colliding_runs (v : View p g s f) (r : reports.Reports) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    reports.validation.Reports.colliding r g s i ⦃ _ => True ⦄ := by
  unfold reports.validation.Reports.colliding
  go v.body low as a ⟨read,_⟩
  dsimp only
  go iter_runs a.properties as it rest
  exact colliding_loop v low _ it r rest (v.declared a (List.mem_of_getElem? read))

private theorem collisions_loop (v : View p g s f) (selected : Bool) :
    ∀ (xs : List graph.Instance) it r, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      reports.validation.Reports.collisions_loop it r g s selected ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r rest _
    rw [reports.validation.Reports.collisions_loop.eq_def,exhausted rest,bind_ok]
    quick
  | cons i xs ih =>
    intro it r rest all
    obtain ⟨jt,get,later⟩ := more rest
    have here := all i List.mem_cons_self
    have rest := fun x hit => all x (List.mem_cons_of_mem _ hit)
    rw [reports.validation.Reports.collisions_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    split
    · go colliding_runs v r here as r1 _
      exact ih jt r1 later rest
    · go level_runs v.ground here as l _
      split
      · go colliding_runs v r here as r1 _
        exact ih jt r1 later rest
      · exact ih jt r later rest

theorem View.collisions_runs (v : View p g s f) (r : reports.Reports) (order : Slice graph.Instance)
    (all : ∀ i ∈ order.val, i.val < p.bodies.val.length) (selected : Bool) :
    reports.validation.Reports.collisions r g s order selected ⦃ _ => True ⦄ := by
  unfold reports.validation.Reports.collisions
  go slice_runs order as it rest
  exact collisions_loop v selected _ it r rest all

private theorem rows_loop (v : View p g s f) : ∀ (xs : List scope.Row) it found, Rest it xs →
    (∀ r ∈ xs, Written p r.value) →
      reports.validation.first_row_loop it g found ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it found rest _
    rw [reports.validation.first_row_loop.eq_def,exhausted rest,bind_ok]
    quick
  | cons r xs ih =>
    intro it found rest all
    obtain ⟨jt,get,later⟩ := more rest
    have here := all r List.mem_cons_self
    have rest := fun x hit => all x (List.mem_cons_of_mem _ hit)
    rw [reports.validation.first_row_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    split
    · go v.plain le_rfl here as m low
      go v.expr low as e _
      exact ih jt _ later rest
    · exact ih jt _ later rest

private def entrance (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance) :
    Result (Option graph.Site) := do
  let l ← scope.Scopes.level s i
  match l.ingress with
  | none => ok none
  | some i1 =>
    match i1 with
    | .Prelude => ok none
    | .Math => ok none
    | .Root => reports.validation.first_row g s i
    | .Member m => do
      let p ← graph.Graph.property g m
      ok p.site
    | .Arm _ _ => ok none
    | .Block n => do
      let e ← graph.Graph.expr g n
      ok e.extent
    | .Inline n => do
      let e ← graph.Graph.expr g n
      ok e.extent

private theorem entrance_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) : entrance g s i ⦃ _ => True ⦄ := by
  unfold entrance
  have whole := level_runs v.ground low
  go level_runs v.ground low as l ⟨read,_⟩
  have seat := v.seats l (List.mem_of_getElem? read)
  unfold Seated at seat
  cases eq : l.ingress with
  | none => quick
  | some x =>
    rw [eq] at seat
    cases x with
    | Member m =>
      dsimp only
      go v.property seat as q _
      quick
    | Root =>
      dsimp only
      unfold reports.validation.first_row
      rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
      dsimp only
      go iter_runs l.written as it rest
      exact rows_loop v _ it none rest seat
    | Block n =>
      dsimp only
      go stored_runs (v.low seat) as e _
      quick
    | Inline n =>
      dsimp only
      go stored_runs (v.low seat) as e _
      quick
    | _ => quick

private theorem anchor_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    reports.validation.inferred_anchor g s f i ⦃ _ => True ⦄ := by
  have next := entrance_runs v low
  unfold reports.validation.inferred_anchor
  go summary_runs v.held low as y ⟨_,good⟩
  dsimp only
  go get_runs _ _ as o got
  cases o with
  | none => exact next
  | some x =>
    dsimp only
    rw [deref_val] at got
    go stored_runs (v.low (good.inputs x (List.mem_of_getElem? got.symm))) as e _
    cases e.site with
    | none => exact next
    | some _ => quick

private theorem outputs_loop (v : View p g s f) :
    ∀ (xs : List graph.Instance) it r, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      reports.validation.Reports.outputs_loop it r g s f ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r rest _
    rw [reports.validation.Reports.outputs_loop.eq_def,exhausted rest,bind_ok]
    quick
  | cons i xs ih =>
    intro it r rest all
    obtain ⟨jt,get,later⟩ := more rest
    have here := all i List.mem_cons_self
    have rest := fun x hit => all x (List.mem_cons_of_mem _ hit)
    have next := fun r => ih jt r later rest
    rw [reports.validation.Reports.outputs_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go v.body here as a ⟨_,ok⟩
    refine via (fun _ => True) (by quick) fun b _ => ?_
    split
    · go items_runs ok.2.2.1 as ps _
      refine via (fun _ => True) (returns rfl trivial) fun b1 _ => ?_
      split
      · exact next r
      go bundle_runs ok.2.1 as xs _
      refine via (fun _ => True) (returns rfl trivial) fun b2 _ => ?_
      split
      · go v.text_runs here as b3 _
        split
        · go anchor_runs v here as o _
          cases o with
          | none => exact next r
          | some site =>
            dsimp only
            go invalid_runs _ _ _ as r1 _
            exact next r1
        · exact next r
      · exact next r
    · exact next r

theorem View.outputs_runs (v : View p g s f) (r : reports.Reports) (order : Slice graph.Instance)
    (all : ∀ i ∈ order.val, i.val < p.bodies.val.length) :
    reports.validation.Reports.outputs r g s f order ⦃ _ => True ⦄ := by
  unfold reports.validation.Reports.outputs
  go slice_runs order as it rest
  exact outputs_loop v _ it r rest all

/-- One refused target is reported, unless a loaded body hides it. -/
private def told (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (i : graph.Instance)
    (n : graph.Node) (site : graph.Site) (why : reports.validation.Failure) (it : Iter graph.Node)
    (r : reports.Reports) : Result reports.Reports := do
  let (n1, why1, b4) ← match why with
    | .Builtin head => do
      let b5 ← if head = n then ok true else ok false
      ok (n, reports.validation.Failure.Builtin head, b5)
    | .Family => ok (n, reports.validation.Failure.Family, false)
    | .Parameters _ => ok (n, why, false)
    | .Unknown _ => ok (n, why, false)
    | .Missing _ _ => ok (n, why, false)
    | .Private _ _ => ok (n, why, false)
    | .Branch _ _ => ok (n, why, false)
    | .Reference _ => ok (n, why, false)
  if b4 then
    let b5 ← reports.validation.undescribed s i
    if b5 then reports.validation.Reports.providers_loop0_loop0 it r g s f i
    else
      let r1 ← reports.validation.Reports.invalid r site (.Target n1 why1)
      reports.validation.Reports.providers_loop0_loop0 it r1 g s f i
  else
    let r1 ← reports.validation.Reports.invalid r site (.Target n1 why1)
    reports.validation.Reports.providers_loop0_loop0 it r1 g s f i

private theorem told_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {it : Iter graph.Node}
    (next : ∀ r, reports.validation.Reports.providers_loop0_loop0 it r g s f i ⦃ _ => True ⦄)
    (n : graph.Node) (site : graph.Site) (why : reports.validation.Failure) (r : reports.Reports) :
    told g s f i n site why it r ⦃ _ => True ⦄ := by
  unfold told
  refine via (fun _ => True) (by quick) fun x _ => ?_
  obtain ⟨n1,why1,b4⟩ := x
  simp only [uncurry_apply_pair]
  split
  · go v.undescribed_runs low as b5 _
    split
    · exact next r
    · go invalid_runs _ _ _ as r1 _
      exact next r1
  · go invalid_runs _ _ _ as r1 _
    exact next r1

private theorem targets_loop (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) : ∀ (xs : List graph.Node) it r, Rest it xs →
      (∀ n ∈ xs, Written p n) →
      reports.validation.Reports.providers_loop0_loop0 it r g s f i ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r rest _
    rw [reports.validation.Reports.providers_loop0_loop0.eq_def,exhausted rest,bind_ok]
    quick
  | cons n xs ih =>
    intro it r rest all
    obtain ⟨jt,get,later⟩ := more rest
    have here := all n List.mem_cons_self
    have rest := fun x hit => all x (List.mem_cons_of_mem _ hit)
    have next := fun r => ih jt r later rest
    rw [reports.validation.Reports.providers_loop0_loop0.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go site_runs s n as o _
    cases o with
    | none => exact next r
    | some edge =>
      dsimp only
      refine via (fun _ => True) (by quick) fun b _ => ?_
      split
      · go v.expr here as e _
        cases e.site with
        | none => exact next r
        | some site =>
          dsimp only
          go v.check_runs here as o2 _
          cases o2 with
          | none => exact next r
          | some why =>
            dsimp only
            refine via (fun _ => True) (by quick) fun b1 _ => ?_
            go v.target_runs low here _ as b2 _
            split
            · refine via (fun _ => True) (by quick) fun b3 _ => ?_
              split
              · go v.absence_runs low as b4 _
                split
                · exact told_runs v low next n site why r
                · exact next r
              · exact told_runs v low next n site why r
            · exact next r
      · exact next r

private theorem providers_loop (v : View p g s f) :
    ∀ (xs : List graph.Instance) it r, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      reports.validation.Reports.providers_loop0 it r g s f ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r rest _
    rw [reports.validation.Reports.providers_loop0.eq_def,exhausted rest,bind_ok]
    quick
  | cons i xs ih =>
    intro it r rest all
    obtain ⟨jt,get,later⟩ := more rest
    have here := all i List.mem_cons_self
    have rest := fun x hit => all x (List.mem_cons_of_mem _ hit)
    rw [reports.validation.Reports.providers_loop0.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go level_runs v.ground here as l ⟨_,written⟩
    go iter_runs l.occurrences as inner first
    go targets_loop v here _ inner r first written as r1 _
    exact ih jt r1 later rest

theorem View.providers_runs (v : View p g s f) (r : reports.Reports) (order : Slice graph.Instance)
    (all : ∀ i ∈ order.val, i.val < p.bodies.val.length) :
    reports.validation.Reports.providers r g s f order ⦃ _ => True ⦄ := by
  unfold reports.validation.Reports.providers
  go slice_runs order as it rest
  exact providers_loop v _ it r rest all

end RustM4.Configured.SourceScheduledChecks
