import Proofs.M4.SourceScheduledChecksReads

/-! The fixed verdicts about open targets. They follow transparent
references from body to body. A table of the bodies met before ends that
walk, and each of its steps climbs the levels a few times. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

/-! One question about two levels. -/

private theorem around_runs {k : Nat} {o : Option graph.Instance}
    (up : Climb s k o) : ∀ t : scope.Index Unit, Aligned t →
      t.entries.val.length + k ≤ Usize.max →
      «structure».deferred.held_loop0 o s t ⦃ u => Aligned u ⦄ := by
  induction up with
  | top =>
    intro t ok _
    rw [«structure».deferred.held_loop0.eq_def]
    exact returns rfl ok
  | @up j i l read rest ih =>
    intro t ok room
    have here := (SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read
    rw [«structure».deferred.held_loop0.eq_def]
    simp only [here,bind_ok]
    split
    · obtain ⟨fresh,u,put,good,_,size⟩ := Ownership.insert ok i 0#usize () (by omega)
      simp only [put,bind_ok,uncurry_apply_pair,here]
      apply ih u good
      split at size
      · rw [size.1,List.length_append,List.length_singleton]
        omega
      · subst size
        omega
    · simp only [bind_ok,uncurry_apply_pair,here]
      exact ih t ok (by omega)

private theorem inside_runs (v : View p g s f) {t : scope.Index Unit} (ok : Aligned t) {k : Nat}
    {o : Option graph.Instance} (up : Climb s k o) : ∀ b : Bool,
      «structure».deferred.held_loop1 o g s t b ⦃ _ => True ⦄ := by
  induction up with
  | top =>
    intro b
    rw [«structure».deferred.held_loop1.eq_def]
    quick
  | @up j i l read rest ih =>
    intro b
    have low := Climb.inside v.ground (.up read rest)
    have here := (SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read
    rw [«structure».deferred.held_loop1.eq_def]
    dsimp only
    go index_runs ok i 0#usize as o _
    split
    · quick
    go v.body low as a _
    split
    · quick
    rw [here,bind_ok]
    exact ih true

theorem View.held_runs (v : View p g s f) {i j : graph.Instance}
    (one : i.val < p.bodies.val.length) (two : j.val < p.bodies.val.length) :
    «structure».deferred.held g s i j ⦃ _ => True ⦄ := by
  unfold «structure».deferred.held
  go level_runs v.ground two as l _
  split
  · quick
  obtain ⟨t,new,ok,nil,_⟩ := Ownership.empty Unit
  have wide := SourceScheduledSettlement.small_max
  rw [new,bind_ok]
  go around_runs (v.ground.climb i one) t ok (by simp [nil]; omega) as u good
  exact inside_runs v good (v.ground.climb j two) false

/-- A declaration and its level, both stored. -/
def Placed (p : graph.Graph) (x : «structure».deferred.Place) : Prop :=
  x.body.val < p.bodies.val.length ∧ x.at.val < p.bodies.val.length

theorem View.signature_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {x : «structure».deferred.Place} (ok : Placed p x) :
    «structure».deferred.signature g s i x ⦃ _ => True ⦄ := by
  unfold «structure».deferred.signature
  go v.body ok.1 as a _
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · quick
  go level_runs v.ground ok.1 as l _
  split
  · go v.held_runs low ok.2 as b _
    quick
  · quick

private theorem directive_runs (v : View p g s f) {n : graph.Name} {x : graph.Node}
    (low : x.val < g.nodes.val.length) : modules.directive g n x ⦃ _ => True ⦄ := by
  unfold modules.directive
  go stored_runs low as e get
  have term := v.terms e (List.mem_of_getElem? get)
  cases eq : e.term
  case Call c args =>
    rw [eq] at term
    have low : c.val < g.nodes.val.length := by
      cases term with
      | ordinary t => exact t.1
    dsimp only
    go stored_runs low as e1 _
    quick
  all_goals quick

private theorem holder_runs (v : View p g s f) {m : graph.Member}
    (low : m.val < p.members.val.length) (n : graph.Name) :
    modules.discover.holder g m n ⦃ _ => True ⦄ := by
  unfold modules.discover.holder modules.discover.holding
  go v.property low as q ⟨inside,_⟩
  go v.body inside as a ⟨_,ok⟩
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · dsimp only
    split
    · go items_runs ok.2.2.1 as xs _
      refine via (fun _ => True) (returns rfl trivial) fun b _ => ?_
      split
      · go bundle_runs ok.1 as ys _
        refine via (fun _ => True) (returns rfl trivial) fun b _ => ?_
        split
        · refine via (fun _ => True) (returns rfl trivial) fun b _ => ?_
          split
          · go only_runs ok.2.1 as o mem
            cases o with
            | none => quick
            | some x =>
              dsimp only
              obtain ⟨r,read,hit⟩ := mem x rfl
              have stored := v.rows r (List.mem_of_getElem? read) x hit
              go directive_runs v stored as o _
              quick
          · quick
        · quick
      · quick
    · quick
  · quick

theorem View.loads_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    «structure».deferred.Facts.loads f g s i .Completed ⦃ _ => True ⦄ := by
  unfold «structure».deferred.Facts.loads
  go level_runs v.ground low as l ⟨read,_⟩
  go v.property v.directive as q _
  have seat := v.seats l (List.mem_of_getElem? read)
  refine via (fun _ => True) ?_ fun b _ => ?_
  · cases eq : l.ingress with
    | none => quick
    | some x =>
      cases x with
      | Member m =>
        simp only [Seated,eq] at seat
        exact holder_runs v seat _
      | _ => quick
  · dsimp only
    rw [bind_ok]
    quick

private theorem algorithm_runs {n : graph.Node} (low : n.val < g.nodes.val.length) :
    «structure».deferred.Facts.algorithm f g n ⦃ _ => True ⦄ := by
  unfold «structure».deferred.Facts.algorithm
  go stored_runs low as e _
  quick

private theorem empty_runs {α : Type} (xs : Slice α) : core.slice.Slice.is_empty xs ⦃ _ => True ⦄ :=
  returns rfl trivial

/-- What is asked about a lone row. -/
private def follow (f : «structure».Facts) (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance)
    (x : «structure».deferred.Place) (n : graph.Node) (free : Bool) :
    Result «structure».deferred.Shape := do
  let e ← graph.Graph.expr g n
  let b5 ← «structure».referring e.term
  if b5 then
    if free then
      let b6 ← «structure».static_path g n
      if b6 then ok .Reference
      else
        let b7 ← «structure».deferred.Facts.algorithm f g n
        if b7 then ok .Reference
        else
          let b8 ← «structure».deferred.signature g s i x
          if b8 then ok .Own else ok .Undecided
    else
      let b6 ← «structure».deferred.signature g s i x
      if b6 then ok .Own else ok .Undecided
  else ok .Own

private theorem follow_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {x : «structure».deferred.Place} (ok : Placed p x)
    {n : graph.Node} (stored : n.val < g.nodes.val.length) (chain : Finite g n) (free : Bool) :
    follow f g s i x n free ⦃ _ => True ⦄ := by
  unfold follow
  go stored_runs stored as e _
  refine via (fun _ => True) (by unfold «structure».referring; quick) fun b5 _ => ?_
  split
  · split
    · go static_path_runs chain as b6 _
      split
      · quick
      go algorithm_runs (f := f) stored as b7 _
      split
      · quick
      go v.signature_runs low ok as b8 _
      quick
    · go v.signature_runs low ok as b8 _
      quick
  · quick

set_option maxHeartbeats 1000000 in
/-- The structure of a body in the completed view. Only a lone row is
followed, and it ends. -/
theorem View.shape_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {x : «structure».deferred.Place} (ok : Placed p x) :
    «structure».deferred.Facts.shape f g s i x .Completed ⦃ _ => True ⦄ := by
  unfold «structure».deferred.Facts.shape
  go v.body ok.1 as a ⟨read,fields⟩
  dsimp only
  rw [bind_ok,ite_eq_left rfl]
  cases a.kind
  case Alias t r u =>
    dsimp only
    quick
  all_goals
    dsimp only
    go v.lone ok.1 as o ⟨y,summary,eq,_⟩
    cases o with
    | none => quick
    | some row =>
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
      go v.unbraced ok.1 as b _
      cases b with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        quick
      | true =>
        simp only [↓reduceIte]
        go only_runs fields.2.1 as o1 mem
        go items_runs fields.2.2.1 as ps _
        go empty_runs ps as free _
        simp only [bind_ok]
        cases o1 with
        | none => quick
        | some n =>
          obtain ⟨r,row,hit⟩ := mem n rfl
          have stored := v.rows r (List.mem_of_getElem? row) n hit
          have chain := v.finite x.body y a r summary (by rw [← eq]; simp) read row n hit
          simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
          exact follow_runs v low ok stored chain _

end RustM4.Configured.SourceScheduledChecks
