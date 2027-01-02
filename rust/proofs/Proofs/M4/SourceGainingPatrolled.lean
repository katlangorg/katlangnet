import Proofs.M4.SourceGainingPatrol

/-! The whole detection walk. First
the bodies and expressions that it has not met decrease, then what is left on
the stack. A stop of the evidence ends the walk as well. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {u : overlay.Map}
  {z : budget.Meter} {i : graph.Instance} {n : graph.Node}
  {Fit : katlang_kernel.«structure».gain.Gains → Prop} {y : katlang_kernel.reports.detection.State}
  {o : reports.Reports} {bs ns : List Nat} {xs : List reports.detection.Step}

private theorem step_runs (c : Course g p s f u z Fit) {x : reports.detection.Step}
    (t : Trip g p Fit y.seen y.gains o.imports bs ns) (h : Todo g s bs ns (x::xs))
    (stack : RustM4.Stack y.work xs) :
    katlang_kernel.reports.detection.State.step y p s f u x o
      ⦃ Later g p s Fit bs ns (efforts g s (x::xs)) ⦄ := by
  cases x with
  | Enter x => exact enters c t h stack
  | Check i => exact body_checks c t h stack
  | Visit n => exact visits c t h stack
  | Children n k => exact follows c t h stack
  | Arguments r k => exact passes c t h stack
  | MemberGrace n =>
    have here : SourceScheduledResolution.Whole g n := h.valid _ List.mem_cons_self
    unfold katlang_kernel.reports.detection.State.step
    dsimp only
    obtain ⟨⟨y1,o1⟩,run,same,x,good,eq⟩ := finishes (c.settling.grace c.toBoard y t.fit here o)
    refine returns run ?_
    dsimp only at same eq
    subst eq
    have t1 : Trip g p Fit y.seen x o1.imports bs ns := by
      rw [same]
      exact t.gains good
    exact t1.gone (y := {y with gains := x}) h stack

private theorem loop_runs (c : Course g p s f u z Fit) :
    ∀ (k m : Nat) (y : katlang_kernel.reports.detection.State) (o : reports.Reports) (bs ns : List Nat)
      (xs : List reports.detection.Step),
      (g.bodies.val.length + g.nodes.val.length) - (bs.length + ns.length) = k →
      efforts g s xs = m → Trip g p Fit y.seen y.gains o.imports bs ns → Todo g s bs ns xs →
      RustM4.Stack y.work xs → katlang_kernel.reports.detection.Reports.detection_loop o p s f u y
        ⦃ r => Filed (units p) r.1.imports ∧ Fit r.2 ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k outer =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m inner =>
    intro y o bs ns xs left size t h stack
    rw [katlang_kernel.reports.detection.Reports.detection_loop.eq_def]
    unfold katlang_kernel.«structure».gain.Gains.stopped
    rw [bind_ok]
    dsimp only
    split
    case isFalse => exact returns rfl ⟨t.filed,t.fit⟩
    cases xs with
    | nil =>
      rw [stack.nil,bind_ok]
      exact returns rfl ⟨t.filed,t.fit⟩
    | cons x xs =>
      obtain ⟨w,run,rest⟩ := stack.pop
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      refine via _ (step_runs c (y := {y with work := w}) t h rest) ?_
      rintro ⟨y1,o1⟩ ⟨bs1,ns1,xs1,t1,h1,stack1,less⟩
      simp only [uncurry_apply_pair]
      rcases less with more | ⟨same,less⟩
      · have bound := t1.bound
        exact outer _ (by omega) _ y1 o1 bs1 ns1 xs1 rfl rfl t1 h1 stack1
      · exact inner _ (size ▸ less) y1 o1 bs1 ns1 xs1 (by omega) rfl t1 h1 stack1

/-- A meter keeps its first stop. -/
private theorem stop_runs (z : budget.Meter) (stop : budget.Stop) :
    budget.Meter.stop z stop ⦃ y => y = z ∨ z.failure = none ∧ y = {z with failure := some stop} ⦄ := by
  unfold budget.Meter.stop
  dsimp only
  split
  case isTrue yes =>
    refine returns rfl (.inr ⟨?_,rfl⟩)
    cases fail : z.failure with
    | none => rfl
    | some old => rw [fail] at yes; cases yes
  case isFalse => exact returns rfl (.inl rfl)

/-- The detection walk returns, and its table of imports stays short. The
meter of the operation stays as it was, or it takes the first stop of the
evidence, which is one of its own limits. -/
theorem detects_runs (c : Course g p s f u z Fit) (filed : Filed (units p) o.imports)
    (root : Option graph.Instance) (low : ∀ i, root = some i → i.val < g.bodies.val.length)
    (decided : Bool) :
    katlang_kernel.reports.detection.Reports.detection o p s f u (root,decided) z
      ⦃ r => Filed (units p) r.1.imports ∧ (r.2 = z ∨ z.failure = none ∧
        (r.2 = {z with failure := some (.Work z.max_work)} ∨
          r.2 = {z with failure := some (.Storage z.max_storage)})) ⦄ := by
  unfold katlang_kernel.reports.detection.Reports.detection
  obtain ⟨w,new,stack⟩ := RustM4.Stack.fresh reports.detection.Step
  obtain ⟨t,fresh,good,nil,_⟩ := Ownership.empty Unit
  obtain ⟨x,start,fit⟩ := c.settling.new
  simp only [uncurry_apply_pair]
  rw [new,bind_ok,fresh,bind_ok,start,bind_ok]
  have trip : Trip g p Fit t x o.imports [] [] :=
    ⟨good,by simp [nil],by simp,by simp,⟨List.nodup_nil,List.nodup_nil⟩,⟨by simp,by simp⟩,fit,filed⟩
  refine via (fun w => ∃ xs, RustM4.Stack w xs ∧ Todo g s [] [] xs) ?_ ?_
  · cases root with
    | none => exact returns rfl ⟨[],stack,by simp,by simp [over,cap]⟩
    | some i =>
      obtain ⟨w1,put,pile⟩ := finishes (stacked stack (.Enter ⟨i,none⟩)
        (by have := RustM2.room; simp; omega))
      refine returns put ⟨_,pile,?_,by simp [over,cap,breadth]⟩
      intro v hit
      rw [List.mem_singleton.mp hit]
      exact low i rfl
  · rintro w ⟨xs,stack,todo⟩
    refine via _ (loop_runs c _ _ _ _ [] [] xs rfl rfl trip todo stack) ?_
    rintro ⟨o1,x1⟩ ⟨filed1,fit1⟩
    simp only [uncurry_apply_pair]
    unfold katlang_kernel.«structure».gain.Gains.stopped
    rw [bind_ok]
    cases fail : x1.uses.meter.failure with
    | none => exact returns rfl ⟨filed1,.inl rfl⟩
    | some stop =>
      dsimp only
      refine via _ (stop_runs z stop) (fun y ok => returns rfl ⟨filed1,?_⟩)
      refine ok.imp id fun ⟨clean,eq⟩ => ⟨clean,?_⟩
      rcases c.settling.limits x1 fit1 stop fail with rfl | rfl
      · exact .inl eq
      · exact .inr eq

end RustM4.Configured.SourceGaining
