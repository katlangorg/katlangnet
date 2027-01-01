import Proofs.M4.SourceSheetResolutionFrame

/-! Resolution through the actual stages, including the branches before
completion is known. The starting scopes visit just the root and its
possible clause. Settlement cannot insert a region or reorder the two. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

structure Opening where
  t : Text
  p : Parsed
  g : graph.Graph
  l : Loaded
  x : graph.Algorithm
  row : graph.Node
  c : Option Cast
  m : budget.Meter
  s : Analysis
  entry : Entered t p g l x row c
  start : Started l m s

structure Settled (o : Opening) where
  u : scope.Scopes
  f : «structure».Facts
  layers : «structure».solve.Layers
  a : budget.Meter
  settle : «structure».settle o.s.program o.s.scopes o.s.facts o.s.deferred.layers o.s.meter =
    .ok (u,f,layers,a)

structure Detected (o : Opening) extends Settled o where
  empty : overlay.Map
  map : overlay.Map
  h : graph.Graph
  extendMap : overlay.Map.extend o.s.map o.s.program = .ok empty
  detect : overlay.Map.detect empty o.s.program f u = .ok (map,h)

structure Picked (o : Opening) extends Detected o where
  k : graph.Graph
  sel : signature.Selection
  b : budget.Meter
  choose : signature.complete h u f map o.s.selection a = .ok (k,sel,b)

structure Edited (o : Opening) extends Picked o where
  ed : rewrite.Rewrites
  z : graph.Graph
  overlay : katlang_kernel.overlay.Map
  clock : budget.Meter
  applyStep : rewrite.apply k map u f sel b = .ok (ed,z,overlay,clock)

variable {o : Opening} {r : Analysis}

theorem Opening.order (o : Opening) : Leveled o.l.prelude o.s.scopes o.c ∧
    Placid o.l.program (Cast.key o.c 0#usize) o.l.prelude o.s.scopes := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have shape := load.scene.route (k := Cast.key o.c 0#usize) (by intro d e; rw [e]; rfl)
  exact ⟨o.start.leveled load.root shape load.blank,o.start.placid load.root shape load.blank⟩

theorem Opening.blank (o : Opening) : o.s.reports.errors.val = 0 ∧ o.s.reports.refused = false := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have run := o.start.fields.notices
  simp only [load.known,Bool.false_eq_true,↓reduceIte] at run
  have make := load.quiet.trans run
  rw [reports.Reports.new] at make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  have eq := Result.ok_injective make
  rw [←eq]
  exact ⟨load.clean,rfl⟩

theorem unchangedRegions {s u : scope.Scopes} (steps : Ownership.Settlement.Updates u s) :
    u.regions = s.regions := by
  induction steps with
  | refl => rfl
  | promoted _ _ ih | excluded _ _ ih | flag _ _ ih => exact ih

theorem Settled.order (q : Settled o) :
    q.u.order.val = 0#usize :: (o.c.map fun d => d.prop.body).toList ∧
    q.u.regions.val = [] ∧ q.u.captures = o.s.scopes.captures ∧
    q.u.properties = o.s.scopes.properties ∧
    Placid o.l.program (Cast.key o.c 0#usize) o.l.prelude q.u := by
  have change := Ownership.Settlement.updates q.settle
  have steps := Ownership.Settlement.tracks q.settle
  exact ⟨by rw [steps.order]; exact o.order.1.order,by rw [unchangedRegions change]; exact o.start.eager,
    steps.captures,steps.properties,o.order.2.settled change⟩

theorem Detected.kept (q : Detected o) : Kept o.l.program q.h := by
  rw [←o.start.fields.table]
  exact (Editing.overlay_Map_detect ..).run _ q.detect

theorem Picked.lists (q : Picked o) : Lists q.h q.k :=
  (Selecting.signature_complete ..).run _ q.choose

theorem Edited.kept (q : Edited o) : Kept q.k q.z :=
  (Editing.rewrite_apply ..).run _ q.applyStep

/-- Selection records the meter test after processing the equations.
A refusal is a different test, made by the rewrite pass. -/
theorem Picked.finished (q : Picked o) (ready : q.f.settled = true)
    (first : q.a.failure = none) (second : q.b.failure = none) : q.sel.finished = true := by
  have run := q.choose
  rw [signature.complete] at run
  obtain ⟨_,_,run⟩ := returned run
  simp only [ready,first,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  have eq := congrArg (fun x : graph.Graph × signature.Selection × budget.Meter =>
    x.2.1.finished = core.option.Option.is_none x.2.2.failure) (Result.ok_injective run)
  have last : q.sel.finished = core.option.Option.is_none q.b.failure := eq.mp rfl
  rw [last,second]
  rfl

theorem Edited.complete (q : Edited o) (finished : q.sel.finished = true)
    (accepted : Lifting.blocked q.sel 0#usize = false) (clear : q.clock.failure = none) :
    q.ed.complete = true := by
  have run := q.applyStep
  rw [rewrite.apply] at run
  obtain ⟨_,_,run⟩ := returned run
  simp only [finished,Lifting.refusal_range,accepted,bind_ok,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
  have eq := congrArg (fun x : rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter =>
    x.1.complete = core.option.Option.is_none x.2.2.2.failure) (Result.ok_injective run)
  have last : q.ed.complete = core.option.Option.is_none q.clock.failure := eq.mp rfl
  rw [last,clear]
  rfl

/-- What the diagnostic tail publishes on the successful branch. -/
structure Reported (q : Edited o) (r : Analysis) : Prop where
  program : r.program = q.z
  meter : r.meter = q.clock
  root : r.root = o.s.root
  scopes : r.scopes = q.u
  facts : r.facts = q.f
  map : r.map = q.overlay
  complete : r.rewrites.complete = true
  passes : ∃ d v,
    reports.detection.Reports.detection o.s.reports q.z q.u q.f q.overlay o.l.root true = .ok d ∧
    reports.Reports.selection d q.z q.u q.sel = .ok v ∧
    reports.formation.Reports.rewrite v q.z q.sel q.u q.ed q.f q.overlay = .ok r.reports

set_option maxHeartbeats 1500000 in
/-- Split at the two tests that can bypass detection and reporting.
In particular there is no assumption about a bit of the final result. -/
theorem route (o : Opening) (run : resolve o.s o.l.root = .ok r) :
    ∃ a : Settled o, a.a.failure = none →
      ∃ q : Edited o, q.toSettled = a ∧
        (q.sel.finished = true → q.clock.failure = none → q.ed.complete = true → Reported q r) := by
  rw [resolve] at run
  obtain ⟨⟨u,f,k,b⟩,settle,run⟩ := returned run
  refine ⟨⟨u,f,k,b,settle⟩,?_⟩
  intro clear
  change b.failure = none at clear
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨empty,extendMap,run⟩ := returned run
  obtain ⟨⟨h,map⟩,det,run⟩ := returned run
  simp only [clear,core.option.Option.is_none,Option.isNone_none,↓reduceIte] at det
  obtain ⟨⟨_,_⟩,detect,det⟩ := returned det
  cases Result.ok_injective det
  obtain ⟨⟨picked,charged,sel⟩,ch,run⟩ := returned run
  simp only [o.start.fields.check,core.option.Option.is_none,Option.isNone_none,↓reduceIte] at ch
  obtain ⟨⟨_,_,_⟩,choose,ch⟩ := returned ch
  cases Result.ok_injective ch
  obtain ⟨⟨ed,z,overlay,clock⟩,applyStep,run⟩ := returned run
  refine ⟨⟨⟨⟨⟨u,f,k,b,settle⟩,empty,map,h,extendMap,detect⟩,picked,sel,charged,choose⟩,
    ed,z,overlay,clock,applyStep⟩,rfl,?_⟩
  intro finished clean done
  change sel.finished = true at finished
  change clock.failure = none at clean
  change ed.complete = true at done
  have yes : reportable none = .ok true := by simp [reportable]
  simp only [uncurry_apply_pair,core.option.Option.is_none,clear,clean,Option.isNone_none,
    yes,bind_ok,finished,done,↓reduceIte] at run
  obtain ⟨⟨_,_,_,_,_⟩,notice,run⟩ := returned run
  obtain ⟨⟨_,_⟩,emit,notice⟩ := returned notice
  cases Result.ok_injective notice
  obtain ⟨d,detection,emit⟩ := returned emit
  cases Result.ok_injective emit
  simp only [uncurry_apply_pair,done,↓reduceIte] at run
  obtain ⟨v,selection,run⟩ := returned run
  obtain ⟨_,formation,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,done,_,_,detection,selection,formation⟩

end RustM4.Sheet.SourceSheetResolution
