import Proofs.M4.SourceScheduledReportsPatrol

/-! The whole detection walk. First the bodies and expressions that it has
not met decrease, then what is left on the stack. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {clock : budget.Meter}

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {u : overlay.Map}
  {n : graph.Node} {Fit : «structure».gain.Gains → Prop}
  {y : reports.detection.State} {o : reports.Reports} {bs ns : List Nat}
  {xs : List reports.detection.Step}

theorem step_runs (c : Course g p s f u clock Fit) {x : reports.detection.Step}
    (t : Trip g p Fit y.seen y.gains o.imports bs ns) (h : Todo g s bs ns (x::xs))
    (stack : RustM4.Stack y.work xs) :
    reports.detection.State.step y p s f u x o
      ⦃ Later g p s Fit bs ns (efforts g s (x::xs)) ⦄ := by
  cases x with
  | Enter x => exact enters c t h stack
  | Check i => exact body_checks c t h stack
  | Visit n => exact visits c t h stack
  | Children n k => exact follows c t h stack
  | Arguments r k => exact passes c t h stack
  | MemberGrace n =>
    have here : SourceScheduledResolution.Whole g n := h.valid _ List.mem_cons_self
    unfold reports.detection.State.step
    dsimp only
    obtain ⟨⟨y1,o1⟩,run,same,x,good,eq⟩ := finishes (c.grace c.settling y t.fit here o)
    refine returns run ?_
    dsimp only at same eq
    subst eq
    have t1 : Trip g p Fit y.seen x o1.imports bs ns := by
      rw [same]
      exact t.gains good
    exact h.gone (y := {y with gains := x}) stack t1

private theorem loop_runs (c : Course g p s f u clock Fit) : ∀ (k m : Nat) (y : reports.detection.State)
    (o : reports.Reports) (bs ns : List Nat) (xs : List reports.detection.Step),
    (g.bodies.val.length + g.nodes.val.length) - (bs.length + ns.length) = k →
      efforts g s xs = m → Trip g p Fit y.seen y.gains o.imports bs ns → Todo g s bs ns xs →
      RustM4.Stack y.work xs →
      reports.detection.Reports.detection_loop o p s f u y ⦃ z => Filed (units p) z.1.imports ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k outer =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m inner =>
    intro y o bs ns xs left size t h stack
    rw [reports.detection.Reports.detection_loop.eq_def]
    unfold «structure».gain.Gains.stopped
    rw [bind_ok]
    dsimp only
    split
    case isFalse => exact returns rfl t.filed
    cases xs with
    | nil =>
      rw [stack.nil,bind_ok]
      exact returns rfl t.filed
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

/-- The detection walk returns, and its table of imports stays short. -/
theorem detection_runs (c : Course g p s f u clock Fit) (filed : Filed (units p) o.imports)
    (root : Option graph.Instance) (low : ∀ i, root = some i → i.val < g.bodies.val.length)
    (decided : Bool) :
    reports.detection.Reports.detection o p s f u (root,decided) clock
      ⦃ z => Filed (units p) z.1.imports ⦄ := by
  unfold reports.detection.Reports.detection
  obtain ⟨w,new,stack⟩ := RustM4.Stack.fresh reports.detection.Step
  obtain ⟨t,fresh,good,nil,_⟩ := Ownership.empty Unit
  obtain ⟨x,start⟩ : ∃ x, «structure».gain.Gains.new clock = .ok x := by
    unfold «structure».gain.Gains.new «structure».gain.Evidence.new
    obtain ⟨t1,fresh1,_⟩ := Ownership.empty Usize
    obtain ⟨w1,one,_⟩ := RustM4.Stack.fresh (Usize × «structure».gain.Check)
    obtain ⟨w2,two,_⟩ := RustM4.Stack.fresh Usize
    simp [fresh,fresh1,one,two,«structure».gain.Uses.new,budget.Meter.apart]
  simp only [uncurry_apply_pair]
  rw [new,bind_ok,fresh,bind_ok,start,bind_ok]
  have trip : Trip g p Fit t x o.imports [] [] :=
    ⟨good,by simp [nil],by simp,by simp,⟨List.nodup_nil,List.nodup_nil⟩,⟨by simp,by simp⟩,
      c.settling.new x start,filed⟩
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
    rintro ⟨after,last⟩ files
    simp only [uncurry_apply_pair]
    unfold «structure».gain.Gains.stopped
    rw [bind_ok]
    cases failed : last.uses.meter.failure with
    | none => exact returns rfl files
    | some stop =>
      dsimp only
      unfold budget.Meter.stop
      dsimp only
      split <;> rw [bind_ok] <;> exact returns rfl files

end RustM4.Configured.SourceScheduledReports
