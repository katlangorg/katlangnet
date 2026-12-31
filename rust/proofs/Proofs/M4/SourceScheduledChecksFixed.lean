import Proofs.M4.SourceScheduledChecksTargets

/-! The fixed verdict about one target. Its selected names are taken from
a list of pending steps, so every round uses one of them up. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

/-- Names still to be selected. -/
abbrev Steps (x : walk.Pending graph.Name) : Prop :=
  SourceScheduledSettlement.Stack (fun _ => True) 1024 x

abbrev Verdict := «structure».deferred.Question × «structure».deferred.Place × Option Bool × Bool

private theorem hidden_runs (v : View p g s f) {x : «structure».deferred.Place} (ok : Placed p x)
    (view : «structure».deferred.View) :
    «structure».deferred.hidden g s view x ⦃ _ => True ⦄ := by
  unfold «structure».deferred.hidden
  refine via (fun _ => True) (by quick) fun b _ => ?_
  split
  · go level_runs v.ground ok.1 as l _
    split
    · go v.body ok.1 as a _
      quick
    · quick
  · quick

private theorem take_runs {x : walk.Pending graph.Name} (stack : Steps x) :
    ∃ o y, «structure».deferred.take_step x = .ok (o,y) ∧ Steps y ∧
      (o ≠ none → y.cursor.val + 1 = x.cursor.val) := by
  unfold «structure».deferred.take_step
  obtain ⟨⟨o,y⟩,run,rest,low⟩ := finishes (pop_runs stack)
  rw [run,bind_ok,uncurry_apply_pair]
  cases o with
  | none => exact ⟨none,y,rfl,rest,by simp⟩
  | some n => exact ⟨some n,y,rfl,rest,fun _ => (low n rfl).2⟩

/-- One selected name of the path. -/
private def onto (f : «structure».Facts) (g : graph.Graph) (s : scope.Scopes)
    (question : «structure».deferred.Question) (current provider : «structure».deferred.Place)
    (member : graph.Name) (stopped : Option Bool) (target described : Bool) : Result Verdict := do
  let o1 ← scope.Scopes.member s provider.body member
  match o1 with
  | none => ok (question, current, some target, described)
  | some m =>
    let (question2, described2) ←
      if described then do
        let b1 ← match question with
          | .Receiver => ok false
          | .ClosedMiss => ok false
          | .Declaration => ok false
          | .Target => ok false
          | .Missing => ok true
          | .Opened => ok false
        let b2 ←
          if b1 then do
            let o2 ← «structure».Facts.public_member f g s provider.body member
            ok (core.option.Option.is_some o2)
          else ok true
        ok (question, b2)
      else ok (question, false)
    let current2 ← «structure».deferred.Place.member g m
    ok (question2, current2, stopped, described2)

private theorem onto_runs (v : View p g s f) {x y : «structure».deferred.Place} (ok : Placed p x)
    (q : «structure».deferred.Question) (n : graph.Name) (stopped : Option Bool)
    (target described : Bool) :
    onto f g s q x y n stopped target described ⦃ r => Placed p r.2.1 ⦄ := by
  unfold onto
  go member_runs v.ground _ _ as o1 inside
  cases o1 with
  | none => exact returns rfl ok
  | some m =>
    dsimp only
    refine via (fun _ => True) ?_ fun r _ => ?_
    · split
      · refine via (fun _ => True) (by quick) fun b _ => ?_
        refine via (fun _ => True) ?_ fun b _ => by quick
        split
        · go v.named_runs _ _ as o _
          quick
        · quick
      · quick
    · obtain ⟨a,b⟩ := r
      rw [uncurry_apply_pair]
      go v.place_runs (inside m rfl) as y good
      exact returns rfl good

private theorem ended (i : graph.Instance) (q : «structure».deferred.Question) (u t : Bool)
    (w : «structure».deferred.View) (steps : walk.Pending graph.Name)
    (x : «structure».deferred.Place) (stopped : Option Bool) (d : Bool) :
    «structure».deferred.Facts.fixed_loop1 none f g s i q u t w steps x stopped d =
      .ok (q,x,stopped,d) := by
  rw [«structure».deferred.Facts.fixed_loop1.eq_def]

private theorem same : @«structure».deferred.Facts.fixed_loop2 =
    @«structure».deferred.Facts.fixed_loop1 := by
  delta «structure».deferred.Facts.fixed_loop2 «structure».deferred.Facts.fixed_loop1
  rfl

private theorem selected_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (unused target : Bool) :
    ∀ (n : Nat) next (steps : walk.Pending graph.Name) q x stopped d,
      steps.cursor.val = n → Steps steps → Placed p x →
      «structure».deferred.Facts.fixed_loop1 next f g s i q unused target .Completed steps x stopped d
        ⦃ r => Placed p r.2.1 ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro next steps q x stopped d eq stack ok
    cases next with
    | none => exact returns (ended ..) ok
    | some member =>
      rw [«structure».deferred.Facts.fixed_loop1.eq_def]
      dsimp only
      go v.written_runs low ok unused as o good
      refine via (fun r : Verdict => Placed p r.2.1) ?_ fun r okr => ?_
      · cases o with
        | none => exact returns rfl ok
        | some y =>
          have place := good y rfl
          dsimp only
          cases d with
          | true =>
            rw [ite_eq_left rfl]
            go hidden_runs v place _ as b _
            split
            · exact returns rfl ok
            · exact onto_runs v ok q member stopped target true
          | false =>
            rw [ite_eq_right Bool.false_ne_true]
            exact onto_runs v ok q member stopped target false
      · obtain ⟨q1,x1,stopped1,d1⟩ := r
        simp only [uncurry_apply_pair]
        split
        · obtain ⟨o,y,run,rest,less⟩ := take_runs stack
          rw [run,bind_ok,uncurry_apply_pair]
          cases o with
          | none => exact returns (ended ..) okr
          | some k =>
            exact ih y.cursor.val (by have := less (by simp); omega) (some k) y q1 x1 stopped1 d1
              rfl rest okr
        · exact returns (ended ..) okr

/-- What follows the head of a path. -/
private def onwards (f : «structure».Facts) (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance)
    (q : «structure».deferred.Question) (unused target : Bool) (steps : walk.Pending graph.Name)
    (x : «structure».deferred.Place) : Result Bool := do
  let (next, steps2) ← «structure».deferred.take_step steps
  let (question1, current1, stopped, described) ←
    «structure».deferred.Facts.fixed_loop1 next f g s i q unused target .Completed steps2 x none true
  match stopped with
  | none =>
    let o ← «structure».deferred.Facts.written f g s i current1 unused .Completed
    match o with
    | none => ok false
    | some last =>
      if described then
        let b1 ← «structure».deferred.hidden g s .Completed last
        if b1 then ok false
        else
          let b2 ← match question1 with
            | .Receiver => ok false
            | .ClosedMiss => ok false
            | .Declaration => ok true
            | .Target => ok true
            | .Missing => ok false
            | .Opened => ok false
          if b2 then «structure».deferred.signature g s i last else ok true
      else
        let b1 ← match question1 with
          | .Receiver => ok false
          | .ClosedMiss => ok false
          | .Declaration => ok true
          | .Target => ok true
          | .Missing => ok false
          | .Opened => ok false
        if b1 then «structure».deferred.signature g s i last else ok true
  | some answer => ok answer

private theorem onwards_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (q : «structure».deferred.Question) (unused target : Bool)
    {steps : walk.Pending graph.Name} (stack : Steps steps) {x : «structure».deferred.Place}
    (ok : Placed p x) : onwards f g s i q unused target steps x ⦃ _ => True ⦄ := by
  unfold onwards
  obtain ⟨o,y,run,rest,_⟩ := take_runs stack
  rw [run,bind_ok,uncurry_apply_pair]
  obtain ⟨⟨q1,x1,stopped,d⟩,run,place⟩ :=
    finishes (selected_runs v low unused target _ o y q x none true rfl rest ok)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  cases stopped with
  | some answer => quick
  | none =>
    dsimp only
    go v.written_runs low place unused as o good
    cases o with
    | none => quick
    | some z =>
      have final := good z rfl
      dsimp only
      split
      · go hidden_runs v final _ as b _
        split
        · quick
        · refine via (fun _ => True) (by quick) fun b _ => ?_
          split
          · exact v.signature_runs low final
          · quick
      · refine via (fun _ => True) (by quick) fun b _ => ?_
        split
        · exact v.signature_runs low final
        · quick

set_option maxHeartbeats 800000 in
/-- The verdict about a target returns, whether or not its answer is
known. -/
theorem View.target_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {n : graph.Node} (h : Written p n) (unresolved : Bool) :
    «structure».deferred.Facts.fixed_target f g s i n unresolved ⦃ _ => True ⦄ := by
  unfold «structure».deferred.Facts.fixed_target
  refine via (fun q => q = .Missing ∨ q = .Target)
    (by split <;> [exact returns rfl (.inl rfl); exact returns rfl (.inr rfl)]) fun q kind => ?_
  unfold «structure».deferred.Facts.fixed
  go level_runs v.ground low as l _
  split
  · quick
  go v.independent_runs low as unused _
  refine via (fun _ => True) (by quick) fun b _ => ?_
  refine via (fun w => w = .Completed)
    (by rcases kind with rfl | rfl <;> exact returns rfl rfl) fun w eq => ?_
  subst eq
  go stack_new (fun _ => True) as steps stack
  go v.plain le_rfl h as head written
  obtain ⟨⟨steps1,head1⟩,run,inside,pending⟩ := finishes (v.names written stack)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  go v.expr inside as e ⟨_,sound⟩
  cases t : e.term <;> rw [t] at sound <;> try quick
  case Block j =>
    dsimp only
    go v.block_runs sound as x ok
    rw [same]
    exact onwards_runs v low q unused _ pending ok
  case Read k =>
    dsimp only
    go reference_runs v.held inside as r ⟨_,good⟩
    have found := good.resolution
    cases eq : r.resolution <;> rw [eq] at found <;> try quick
    case Missing =>
      dsimp only
      refine via (fun _ => True) (by quick) fun b1 _ => ?_
      split
      · unfold scope.Scopes.select
        go select_runs v.ground (v.ground.climb i low) k .Lexical as o _
        refine via (fun _ => True) (by quick) fun b2 _ => by quick
      · quick
    case Direct m =>
      dsimp only
      go v.place_runs found as x ok
      exact onwards_runs v low q unused _ pending ok

end RustM4.Configured.SourceScheduledChecks
