import Proofs.M4.SourceScheduledSettlementReads
import Proofs.M4.SourceScheduledSettlementSteps

/-! Settle the direct namespace of one lone row. The head and the member
steps after it record at most one wait, and a captured name at most two. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

theorem captured_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) (n : graph.Name) (fuel : Fuel g past cap top f c (k+1)) :
    «structure».opens.Facts.captured f s i n c ⦃ v z => Spaced g v ∧ Fuel g past cap top f z k ⦄ := by
  unfold «structure».opens.Facts.captured
  step with select_runs q (q.climb i inside) as ⟨o⟩
  refine via (fun _ => True) ?_ (fun b _ => ?_)
  · cases o with
    | none => ends trivial
    | some x => cases x <;> ends trivial
  split
  · ends ⟨inside,fuel.weaken (Nat.le_succ k)⟩
  · step with gain_runs q h inside as ⟨b,z,left⟩
    cases b <;> ends ⟨trivial,left⟩

private theorem member_steps0 {n : graph.Node} (at_ : Written g n) {x : walk.Pending graph.Name}
    (stack : Stack (fun _ => True) 0 x) :
    «structure».opens.Facts.direct_row_loop0 g x n ⦃ z => Stack (fun _ => True) 1024 z ⦄ := by
  refine names_runs (g := g) «structure».opens.Facts.direct_row_loop0 ?_ 1024 n x 0 le_rfl at_ stack
  intro x n
  rw [«structure».opens.Facts.direct_row_loop0.eq_def]
  congr 1
  funext e
  cases e.term <;> try rfl
  next o _ => cases o <;> rfl

private theorem member_steps2 {n : graph.Node} (at_ : Written g n) {x : walk.Pending graph.Name}
    (stack : Stack (fun _ => True) 0 x) :
    «structure».opens.Facts.direct_row_loop2 g x n ⦃ z => Stack (fun _ => True) 1024 z ⦄ := by
  refine names_runs (g := g) «structure».opens.Facts.direct_row_loop2 ?_ 1024 n x 0 le_rfl at_ stack
  intro x n
  rw [«structure».opens.Facts.direct_row_loop2.eq_def]
  congr 1
  funext e
  cases e.term <;> try rfl
  next o _ => cases o <;> rfl

private abbrev Walk := walk.Pending graph.Name → «structure».solve.Changes → graph.Instance →
  Option graph.Instance → Option graph.Instance → «structure».Namespace → Bool →
  Result («structure».solve.Changes × Option graph.Instance × Option graph.Instance ×
    «structure».Namespace)

/-- One member step, as both callers write it. -/
private def turn (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (i : graph.Instance)
    (go : Walk) : Walk := fun x c last target wait current stopped => do
  let (o,x1) ← walk.Pending.pop x
  match o with
  | none => .ok (c,target,wait,current)
  | some member => do
    let b ← match current with
      | .Pending => .ok true
      | .Known _ => .ok false
      | .Runtime _ => .ok false
      | .Value => .ok false
      | .Failure => .ok false
    let wait1 ← if b then .ok (some last) else .ok wait
    if stopped then go x1 c last none wait1 current stopped
    else match current with
      | .Pending => go x1 c last none wait1 .Pending stopped
      | .Known body => do
        let o1 ← scope.Scopes.member s body member
        match o1 with
        | none => go x1 c last none wait1 (.Known i) true
        | some m => do
          let p ← graph.Graph.property g m
          let y ← «structure».Facts.summary f p.body
          let (current1,c1) ← «structure».solve.Changes.observe c p.body y.direct
          go x1 c1 p.body (some p.body) wait1 current1 stopped
      | .Runtime _ => go x1 c last none wait1 current stopped
      | .Value => go x1 c last none wait1 .Value stopped
      | .Failure => go x1 c last none wait1 .Failure stopped

private abbrev spread (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (i : graph.Instance) : Walk := fun x c l t w v b =>
  «structure».opens.Facts.direct_row_loop1 x f.prelude.owner f.prelude.math f.prelude.directive
    f.prelude.string f.prelude.algorithm f.prelude.invoke f.prelude.arguments f.summaries
    f.references f.settled f.candidates f.absent f.branch_names f.recovered f.offered f.offers
    f.spreads g s i c l t w v b

private theorem spread_turn (g s f i x c l t w v b) :
    spread g s f i x c l t w v b = turn g s f i (spread g s f i) x c l t w v b := by
  unfold turn spread
  rw [«structure».opens.Facts.direct_row_loop1.eq_def]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨o,x1⟩ := r
  cases o
  · rfl
  · cases v <;> cases b <;> rfl

private theorem plain_turn (g s f i x c l t w v b) :
    «structure».opens.Facts.direct_row_loop3 x f g s i c l t w v b =
      turn g s f i (fun x c l t w v b => «structure».opens.Facts.direct_row_loop3 x f g s i c l t w v b)
        x c l t w v b := by
  unfold turn
  rw [«structure».opens.Facts.direct_row_loop3.eq_def]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨o,x1⟩ := r
  cases o
  · rfl
  · cases v <;> cases b <;> rfl

/-- One walk over the member steps. -/
private theorem walk_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) (go : Walk)
    (step : ∀ x c l t w v b, go x c l t w v b = turn g s f i go x c l t w v b) :
    ∀ m x c last target wait current stopped, x.cursor.val = m →
    Stack (fun _ => True) 1024 x → last.val < g.bodies.val.length → Within g target →
    Within g wait → Spaced g current → Free g past cap top k f c (current = .Pending) →
    go x c last target wait current stopped ⦃ r => Fuel g past cap top f r.1 k ∧ Within g r.2.1 ∧
      Within g r.2.2.1 ∧ Spaced g r.2.2.2 ⦄ := by
  intro m
  induction m with
  | zero =>
    intro x c last target wait current stopped eq stack _ t w v fuel
    rw [step]
    unfold turn
    step with pop_runs stack as ⟨o,y,_,low⟩
    cases o with
    | none => ends ⟨fuel.1,t,w,v⟩
    | some n =>
      have := low n rfl
      omega
  | succ m ih =>
    intro x c last target wait current stopped eq stack l t w v fuel
    rw [step]
    unfold turn
    step with pop_runs stack as ⟨o,y,rest,low⟩
    cases o with
    | none => ends ⟨fuel.1,t,w,v⟩
    | some n =>
      have less : y.cursor.val = m := by have := low n rfl; omega
      dsimp only
      refine via (fun _ => True) ?_ (fun b _ => via (fun w => Within g w) ?_ (fun w1 ok => ?_))
      · cases current <;> ends trivial
      · split
        · ends l
        · ends w
      split
      · exact ih y c last none w1 current stopped less rest l trivial ok v fuel
      cases current
      case Pending => exact ih y c last none w1 _ stopped less rest l trivial ok v fuel
      case Known body =>
        dsimp only
        step with member_runs q as ⟨a,inside'⟩
        cases a with
        | none =>
          exact ih y c last none w1 _ true less rest l trivial ok inside
            (.full (fuel.2 (by simp)))
        | some a =>
          dsimp only
          step with property_runs q (inside' a rfl) as ⟨p,at_⟩
          step with summary_runs h at_ as ⟨z,_,good⟩
          step with free_runs (fuel.2 (by simp)) at_ good.direct as ⟨v1,c1,ok1,left⟩
          exact ih y c1 p.body (some p.body) w1 v1 stopped less rest at_ at_ ok ok1 left
      all_goals exact ih y c last none w1 _ stopped less rest l trivial ok v fuel

/-- The namespace of one row, with the target and the wait it stores. -/
theorem row_runs (q : Ground g s d) (h : Kept g past cap top (k+2) f c) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) {n : graph.Node} (at_ : Written g n) :
    «structure».opens.Facts.direct_row f g s i n c ⦃ v u z => Spaced g v ∧ Kept g past cap top k u z ⦄ := by
  have all := h.weaken (j := k) (by omega)
  have one := h.weaken (j := k+1) (by omega)
  have stored : ∀ (z : «structure».solve.Changes) t w v, Fuel g past cap top f z k → Within g t →
      Within g w → Spaced g v → (do
        let (s1,back) ← «structure».Facts.edit f i
        let u := back {s1 with direct_target := t}
        let (s2,back1) ← «structure».Facts.edit u i
        .ok (v,back1 {s2 with direct_wait := w},z)) ⦃ v u z => Spaced g v ∧ Kept g past cap top k u z ⦄ := by
    intro z t w v fuel ok1 ok2 ok3
    step with edit_runs h.1 inside as ⟨x,back,_,good,put⟩
    obtain ⟨held,same⟩ := put {x with direct_target := t} {good with target := ok1}
    step with edit_runs held inside as ⟨y,back',_,good',put'⟩
    obtain ⟨held',same'⟩ := put' {y with direct_wait := w} {good' with wait := ok2}
    ends ⟨ok3,held',fuel.move (same'.trans same)⟩
  unfold «structure».opens.Facts.direct_row
  step with path_head_runs at_ as ⟨m,low⟩
  step with expr_runs low as ⟨e,_,sound⟩
  cases t : e.term <;> rw [t] at sound
  case Read word =>
    dsimp only
    step with select_runs q (q.climb i inside) as ⟨o,chosen⟩
    cases o with
    | none =>
      dsimp only
      step with gain_runs (k := k+1) q h.1 inside word .OpenHead h.2 as ⟨b,z,left⟩
      cases b
      · branches
        step with captured_runs q h.1 inside word left as ⟨v,z2,ok,left2⟩
        ends ⟨ok,h.1,left2⟩
      · ends ⟨trivial,h.1,left.weaken (Nat.le_succ k)⟩
    | some x =>
      cases x with
      | Parameter => ends ⟨inside,all⟩
      | Property p a =>
        have a_low : a.val < g.members.val.length := chosen
        dsimp only
        split
        · ends ⟨trivial,all⟩
        step with property_runs q a_low as ⟨p,body⟩
        step with stack_new (fun _ : graph.Name => True) as ⟨x,empty⟩
        step with member_steps0 at_ empty as ⟨x1,stack⟩
        step with summary_runs h.1 body as ⟨y,_,good⟩
        step with free_runs one.2 body good.direct as ⟨v1,z1,ok1,left⟩
        obtain ⟨⟨z2,t2,w2,v2⟩,run,a1,a2,a3,a4⟩ := finishes (walk_runs q h.1 inside (top := top)
          (k := k) _ (spread_turn g s f i) _ x1 z1 p.body (some p.body) none v1 false rfl stack
          body body trivial ok1 left)
        simp only [spread] at run
        rw [run,bind_ok]
        exact stored z2 t2 w2 v2 a1 a2 a3 a4
  case Block b =>
    dsimp only
    step with stack_new (fun _ : graph.Name => True) as ⟨x,empty⟩
    step with member_steps2 at_ empty as ⟨x1,stack⟩
    step with summary_runs h.1 sound as ⟨y,_,good⟩
    step with free_runs one.2 sound good.direct as ⟨v1,z1,ok1,left⟩
    obtain ⟨⟨z2,t2,w2,v2⟩,run,a1,a2,a3,a4⟩ := finishes (walk_runs q h.1 inside (top := top)
      (k := k) _ (plain_turn g s f i) _ x1 z1 b (some b) none v1 false rfl stack sound sound
      trivial ok1 left)
    rw [run,bind_ok]
    exact stored z2 t2 w2 v2 a1 a2 a3 a4
  all_goals ends ⟨inside,all⟩

/-- The direct namespace of one body, kept once it is known. -/
theorem direct_runs (q : Ground g s d) (h : Kept g past cap top (k+2) f c) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) :
    «structure».opens.Facts.direct_namespace f g s i c ⦃ u z => Kept g past cap top k u z ⦄ := by
  have all := h.weaken (j := k) (by omega)
  unfold «structure».opens.Facts.direct_namespace
  step with summary_runs h.1 inside as ⟨x,_,good⟩
  refine via (fun _ => True) ?_ (fun b _ => ?_)
  · cases x.direct <;> ends trivial
  split
  case isFalse => ends all
  cases row : x.row with
  | none => ends all
  | some n =>
    dsimp only
    refine via (fun _ => True) ?_ ?_
    · cases x.guard <;> ends trivial
    rintro ⟨w,b1⟩ _
    refine via (fun r => Kept g past cap top k r.1 r.2.1 ∧ Spaced g r.2.2) ?_ ?_
    · split
      · ends ⟨all,inside⟩
      split
      · ends ⟨all,inside⟩
      split
      · refine via (fun _ => True) ?_ (fun b _ => ?_)
        · cases w <;> ends trivial
        split
        · step with row_runs q h inside (good.row n row) as ⟨v,u,z,ok,kept⟩
          ends ⟨kept,ok⟩
        · ends ⟨all,trivial⟩
      · ends ⟨all,trivial⟩
    rintro ⟨u,z,v⟩ ⟨kept,ok⟩
    dsimp only at kept ok ⊢
    refine via (fun _ => True) ?_ (fun b _ => ?_)
    · cases v <;> ends trivial
    split
    · ends kept
    refine via (fun _ => True) ?_ (fun b _ => via (fun y => Kept g past cap top k y z) ?_ (fun y kept' => ?_))
    · cases v <;> ends trivial
    · split
      · step with summary_runs kept.1 inside as ⟨x',_,good'⟩
        refine via (fun _ => True) ?_ (fun last _ => ?_)
        · have target := good'.target
          cases eq : x'.direct_target with
          | none => ends trivial
          | some t =>
            rw [eq] at target
            dsimp only
            step with summary_runs kept.1 target as ⟨x2⟩
            cases x2.direct_miss <;> ends trivial
        · step with edit_runs kept.1 inside as ⟨y,back,_,good2,put⟩
          obtain ⟨held,same⟩ := put {y with direct_miss := some last} {good2 with}
          ends ⟨held,kept.2.move same⟩
      · ends kept
    · step with edit_runs kept'.1 inside as ⟨y2,back,_,good2,put⟩
      obtain ⟨held,same⟩ := put {y2 with direct := v} {good2 with direct := ok}
      ends ⟨held,(kept'.2.move same).keep rfl ⟨rfl,rfl⟩⟩

end RustM4.Configured.SourceScheduledSettlement
