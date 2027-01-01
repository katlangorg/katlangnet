import Proofs.M4.SourceCollectingBodies
import Proofs.M4.SourceScheduledReadingsLimit

/-! No function of the collection changes the limit of the work or the
levels. This holds for every returned flow, with no premise on its room. -/

namespace RustM4.Configured.SourceCollecting

open Aeneas.Std katlang_kernel
open Access Access.Root
open SourceScheduledReadings (pair)

/-- What stays the same: the limit of the work, and the levels. -/
private structure Mark where
  work : Usize
  levels : exposure.levels.Levels

/-- A value that carries a meter or a flow with the marked parts. -/
private class Marked (α : Type) where
  holds : Mark → α → Prop

open Marked (holds)

private instance : Marked budget.Meter := ⟨fun c m => m.max_work = c.work⟩
private instance : Marked exposure.Flow :=
  ⟨fun c f => f.clock.max_work = c.work ∧ f.levels = c.levels⟩
private instance (priority := low) {α β : Type} [Marked α] : Marked (α × β) :=
  ⟨fun c x => holds c x.1⟩
private instance {α β : Type} [Marked β] : Marked (α × β) := ⟨fun c x => holds c x.2⟩

/-- Every result carries the marked parts. -/
private structure Kept {α : Type} [Marked α] (c : Mark) (r : Result α) : Prop where
  run : Returns (holds c) r

variable {α β : Type} {c : Mark}

private theorem Kept.ok [Marked α] (a : α) (same : holds c a) : Kept c (.ok a) := by
  refine ⟨fun b run => ?_⟩
  cases Result.ok_injective run
  exact same

private theorem Kept.fail [Marked α] (e : Error) : Kept c (.fail e : Result α) :=
  ⟨fun _ run => by simp at run⟩

private theorem Kept.step [Marked α] [Marked β] {m : Result α} {k : α → Result β}
    (first : Kept c m) (tail : ∀ a, holds c a → Kept c (k a)) : Kept c (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,one,two⟩ := returned run
  exact (tail a (first.run a one)).run b two

private theorem Kept.skip [Marked β] {m : Result α} {k : α → Result β} (tail : ∀ a, Kept c (k a)) :
    Kept c (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,_,two⟩ := returned run
  exact (tail a).run b two

private theorem Kept.flow [Marked β] {m : Result exposure.Flow} {k : exposure.Flow → Result β}
    (first : Kept c m) (tail : ∀ f : exposure.Flow, f.clock.max_work = c.work →
      f.levels = c.levels → Kept c (k f)) : Kept c (Aeneas.Std.bind m k) :=
  .step first fun f low => tail f low.1 low.2

private theorem Kept.before [Marked β] {m : Result (exposure.Flow × α)}
    {k : exposure.Flow × α → Result β} (first : Kept c m)
    (tail : ∀ (f : exposure.Flow) a, f.clock.max_work = c.work → f.levels = c.levels →
      Kept c (k (f,a))) : Kept c (Aeneas.Std.bind m k) :=
  .step first fun ⟨f,a⟩ low => tail f a low.1 low.2

private theorem Kept.behind [Marked β] {m : Result (α × exposure.Flow)}
    {k : α × exposure.Flow → Result β} (first : Kept c m)
    (tail : ∀ a (f : exposure.Flow), f.clock.max_work = c.work → f.levels = c.levels →
      Kept c (k (a,f))) : Kept c (Aeneas.Std.bind m k) :=
  .step first fun ⟨a,f⟩ low => tail a f low.1 low.2

private theorem Kept.meter [Marked β] {m : Result (α × budget.Meter)}
    {k : α × budget.Meter → Result β} (first : Kept c m)
    (tail : ∀ a (u : budget.Meter), u.max_work = c.work → Kept c (k (a,u))) :
    Kept c (Aeneas.Std.bind m k) :=
  .step first fun ⟨a,u⟩ low => tail a u low

private theorem Kept.clock [Marked β] {m : Result budget.Meter} {k : budget.Meter → Result β}
    (first : Kept c m) (tail : ∀ u : budget.Meter, u.max_work = c.work → Kept c (k u)) :
    Kept c (Aeneas.Std.bind m k) := .step first tail

/-- Open the marked parts of a flow or a meter. -/
local macro "mark_open" h:ident : tactic => `(tactic|
  first | (obtain ⟨_,_⟩ : _ ∧ _ := $h) | skip)

/-- The marked parts of a changed flow are those of an earlier one. -/
local macro "mark_same" : tactic => `(tactic|
  first | assumption | (refine And.intro ?_ ?_ <;> assumption))

local macro "mark_intro" : tactic => `(tactic|
  repeat first | (with_reducible apply pair) | (with_reducible intro))

/-- One step through the body of a function. -/
local macro "mark_step" : tactic => `(tactic|
  first
  | (with_reducible_and_instances apply Kept.ok; mark_same)
  | (with_reducible_and_instances exact Kept.fail _)
  | (with_reducible_and_instances apply Kept.flow; rotate_left; mark_intro)
  | (with_reducible_and_instances apply Kept.meter; rotate_left; mark_intro)
  | (with_reducible_and_instances apply Kept.behind; rotate_left; mark_intro)
  | (with_reducible_and_instances apply Kept.before; rotate_left; mark_intro)
  | (with_reducible_and_instances apply Kept.clock; rotate_left; mark_intro)
  | (with_reducible_and_instances apply Kept.skip; mark_intro)
  | simp only [uncurry_apply_pair]
  | simp only [SourceScheduledReadings.opened]
  | split
  | dsimp only)

/-- Walk through the whole body with the lemmas for the calls inside it. -/
local syntax "mark_walk" "[" term,* "]" : tactic
macro_rules
  | `(tactic| mark_walk [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| repeat' first
      $[| (with_reducible_and_instances apply $ts; mark_same)]*
      | mark_step)

/-- The name of the lemma about a function. -/
private def named (f : Lean.Ident) : Lean.Ident :=
  Lean.mkIdent (`Kept ++ .mkSimple ("_".intercalate (f.getId.components.map (·.toString false))))

private def full (f : Lean.Ident) : Lean.Ident := Lean.mkIdent (`katlang_kernel ++ f.getId)

/-- A function that is no loop, and the calls inside it that pass the parts on. -/
local macro "mark_fun" f:ident "(" xs:ident* ")" "at" m:ident "[" ts:ident,* "]" : command => do
  let ts := ts.getElems.map named
  `(private theorem $(named f) {c : Mark} : ∀ $xs*, holds c $m → Kept c ($(full f) $xs*) := by
      intro $xs* low
      unfold $(full f):ident
      mark_open low
      mark_walk [$[$ts],*])

/-- A loop with the arguments `ys` the same in every round. -/
local macro "mark_loop" f:ident "(" xs:ident* ")" "fixed" "(" ys:ident* ")" "over" "(" zs:ident* ")"
    "at" m:ident "[" ts:ident,* "]" : command => do
  let ts := ts.getElems.map named
  `(private theorem $(named f) {c : Mark} : ∀ $ys* $zs*, holds c $m → Kept c ($(full f) $xs*) := by
      intro $ys*
      suffices all : ∀ $zs*, holds c $m → Returns (holds c) ($(full f) $xs*) from
        fun $zs* low => ⟨all $zs* low⟩
      refine $(Lean.mkIdent ((full f).getId ++ `fixpoint_induct)):ident $ys*
        (motive := fun go => ∀ $zs*, holds c $m → Returns (holds c) (go $zs*)) ?_ ?_
      · frame_admissible
      intro go run
      have ih : ∀ $zs*, holds c $m → Kept c (go $zs*) := fun $zs* low => ⟨run $zs* low⟩
      intro $zs* low
      refine Kept.run ?_
      dsimp only
      mark_open low
      mark_walk [ih,$[$ts],*])

mark_fun budget.Meter.stop (self reason) at self []
mark_fun budget.Meter.allocate (self amount) at self [budget.Meter.stop]
mark_fun budget.Meter.spend (self amount) at self [budget.Meter.stop]
mark_fun budget.Meter.read (self amount) at self [budget.Meter.stop]
mark_fun exposure.settle.Flow.key (self need) at self []
mark_fun exposure.settle.Flow.include (self slot need) at self [budget.Meter.allocate,
  exposure.settle.Flow.key]
mark_loop exposure.collect.Flow.parameter_loop (current self arena scopes reader «name») fixed
  (arena scopes reader «name») over (current self) at self [budget.Meter.read,
  exposure.settle.Flow.include]
mark_fun exposure.Flow.slot (self filter) at self []
mark_fun structure.solve.Changes.settle (self meter) at meter [budget.Meter.allocate,
  budget.Meter.read]
mark_fun structure.queries.Facts.finished (self arena scopes site «name» meter) at meter
  [structure.solve.Changes.settle]
mark_fun planned.exposure.Flow.edge (self «from» reader) at self [budget.Meter.spend]
mark_fun planned.exposure.collect.Flow.bundle (self arena site reader rows work) at self
  [budget.Meter.spend, exposure.Flow.slot, planned.exposure.Flow.edge]
mark_loop planned.exposure.collect.Flow.descend_loop0 (i self arena reader n work) fixed (arena
  reader n) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop1 (i self arena reader n b work) fixed (arena
  reader n b) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop2 (i self arena reader b work) fixed (arena
  reader b) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop3 (i self arena reader work) fixed (arena
  reader) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop4 (i self arena reader n work) fixed (arena
  reader n) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop5 (i self arena reader n work) fixed (arena
  reader n) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop6 (i self arena reader work) fixed (arena
  reader) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop7 (i self arena reader n i1 i2 work) fixed
  (arena reader n i1 i2) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop8 (i self arena reader n n1 o o1 n2 work) fixed
  (arena reader n n1 o o1 n2) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop9 (i self arena reader n o work) fixed (arena
  reader n o) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop10 (i self arena reader k n work) fixed (arena
  reader k n) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop11 (i self arena reader k n n1 work) fixed
  (arena reader k n n1) over (i self work) at self [budget.Meter.spend]
mark_loop planned.exposure.collect.Flow.descend_loop12 (i self arena reader n c work) fixed (arena
  reader n c) over (i self work) at self [budget.Meter.spend]
mark_fun planned.exposure.collect.Flow.descend (self arena site reader term work) at self
  [planned.exposure.Flow.edge, planned.exposure.collect.Flow.bundle,
  planned.exposure.collect.Flow.descend_loop0, planned.exposure.collect.Flow.descend_loop1,
  planned.exposure.collect.Flow.descend_loop2, planned.exposure.collect.Flow.descend_loop3,
  planned.exposure.collect.Flow.descend_loop4, planned.exposure.collect.Flow.descend_loop5,
  planned.exposure.collect.Flow.descend_loop6, planned.exposure.collect.Flow.descend_loop7,
  planned.exposure.collect.Flow.descend_loop8, planned.exposure.collect.Flow.descend_loop9,
  planned.exposure.collect.Flow.descend_loop10, planned.exposure.collect.Flow.descend_loop11,
  planned.exposure.collect.Flow.descend_loop12]
mark_fun planned.exposure.Flow.read (self arena m reader) at self [planned.exposure.Flow.edge]
mark_fun planned.exposure.paths.Flow.crossing (self arena id reader mode) at self
  [planned.exposure.Flow.edge]
mark_loop planned.exposure.paths.Flow.opened_name_loop (current self arena scopes reader through m)
  fixed (arena scopes reader through m) over (current self) at self [budget.Meter.read,
  planned.exposure.Flow.edge, planned.exposure.Flow.read]
mark_fun planned.exposure.paths.Flow.opened_name (self arena scopes site reader selected) at self
  [planned.exposure.paths.Flow.opened_name_loop]
mark_loop planned.exposure.paths.Flow.trail_loop0 (self arena scopes facts map site reader mode
  cursor cross) fixed (arena scopes facts map site reader mode) over (self cursor cross) at self
  [budget.Meter.read, planned.exposure.Flow.read, planned.exposure.paths.Flow.crossing,
  planned.exposure.paths.Flow.opened_name]
mark_loop planned.exposure.paths.Flow.trail_loop1 (self arena scopes facts map site reader mode
  cursor cross) fixed (arena scopes facts map site reader mode) over (self cursor cross) at self
  [budget.Meter.read, planned.exposure.Flow.read, planned.exposure.paths.Flow.crossing,
  planned.exposure.paths.Flow.opened_name]
mark_fun planned.exposure.paths.Flow.trail (self arena scopes facts map site reader n mode) at self
  [planned.exposure.Flow.edge, planned.exposure.paths.Flow.trail_loop0,
  planned.exposure.paths.Flow.trail_loop1]
mark_fun planned.exposure.paths.Flow.path (self arena scopes facts map «at» n) at self
  [planned.exposure.paths.Flow.trail]
mark_loop planned.exposure.collect.Flow.expression_loop (work self arena scopes facts map site)
  fixed (arena scopes facts map site) over (work self) at self [budget.Meter.spend,
  exposure.collect.Flow.parameter_loop, planned.exposure.collect.Flow.bundle,
  planned.exposure.collect.Flow.descend, planned.exposure.Flow.read,
  planned.exposure.paths.Flow.opened_name, planned.exposure.paths.Flow.path]
mark_fun planned.exposure.collect.Flow.expression (self arena scopes facts map «at» n) at self
  [planned.exposure.collect.Flow.expression_loop]
mark_fun planned.exposure.refused.Flow.value (self arena scopes «at» «name» found) at self
  [exposure.settle.Flow.include, planned.exposure.Flow.read,
  planned.exposure.paths.Flow.opened_name]
mark_fun planned.exposure.refused.Flow.name (self arena scopes facts «at» «name») at self
  [structure.queries.Facts.finished, planned.exposure.refused.Flow.value]
mark_fun planned.exposure.refused.Flow.written (self arena scopes facts «at» «name») at self
  [planned.exposure.Flow.read, planned.exposure.refused.Flow.name]
mark_loop planned.exposure.refused.Flow.steps_loop (steps self arena scopes facts «at» block place
  last navigated) fixed (arena scopes facts block) over (steps self «at» place last navigated) at
  self [planned.exposure.Flow.read, planned.exposure.paths.Flow.crossing,
  planned.exposure.refused.Flow.written]
mark_fun planned.exposure.refused.Flow.steps (self arena scopes facts «at» head steps) at self
  [structure.queries.Facts.finished, planned.exposure.refused.Flow.value,
  planned.exposure.refused.Flow.steps_loop]
mark_loop planned.exposure.refused.Flow.refused_loop (work self arena scopes facts i) fixed (arena
  scopes facts i) over (work self) at self [budget.Meter.spend,
  planned.exposure.collect.Flow.bundle, planned.exposure.collect.Flow.descend,
  planned.exposure.refused.Flow.name, planned.exposure.refused.Flow.written,
  planned.exposure.refused.Flow.steps]
mark_fun planned.exposure.refused.Flow.refuses (self arena scopes facts id target) at self
  [planned.exposure.refused.Flow.refused_loop]
mark_loop planned.exposure.paths.Flow.opens_loop0 (iter self arena scopes facts map id) fixed (arena
  scopes facts map id) over (iter self) at self [planned.exposure.paths.Flow.trail,
  planned.exposure.refused.Flow.refuses]
mark_fun planned.exposure.paths.Flow.opens (self arena scopes facts map id) at self
  [planned.exposure.paths.Flow.opens_loop0]
mark_fun planned.exposure.paths.Flow.reference (self arena scopes facts map id target) at self
  [planned.exposure.paths.Flow.trail]
mark_loop planned.exposure.collect.Flow.body_loop0 (iter self arena scopes facts map i root i1)
  fixed (arena scopes facts map i i1) over (iter self root) at self [budget.Meter.spend,
  exposure.Flow.slot, planned.exposure.Flow.edge, planned.exposure.collect.Flow.expression]
mark_loop planned.exposure.collect.Flow.body_loop3 (iter self i) fixed (i) over (iter self) at self
  [planned.exposure.Flow.edge]

private theorem Kept.planned_exposure_collect_Flow_body {c : Mark} :
    ∀ self arena scopes facts map id root, holds c self →
      Kept c (planned.exposure.collect.Flow.body self arena scopes facts map id root) := by
  intro self arena scopes facts map id root low
  unfold planned.exposure.collect.Flow.body
  simp only [rows_same,arms_same]
  mark_open low
  mark_walk [Kept.planned_exposure_Flow_read,Kept.planned_exposure_paths_Flow_opens,
    Kept.planned_exposure_collect_Flow_body_loop0,Kept.planned_exposure_collect_Flow_body_loop3,
    Kept.planned_exposure_collect_Flow_expression,Kept.planned_exposure_paths_Flow_reference]

mark_loop planned.exposure.collect.Flow.collect_loop0_loop0_loop0 (iter self arena v v1 i i1 v2 v3
  v4 i2 i3 i4 i5 v5 v6 facts map id holder) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts
  map id holder) over (iter self) at self [planned.exposure.collect.Flow.expression]
mark_loop planned.exposure.collect.Flow.collect_loop0_loop0 (iter self arena v v1 i i1 v2 v3 v4 i2
  i3 i4 i5 v5 v6 facts map id) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts map id) over
  (iter self) at self [planned.exposure.collect.Flow.collect_loop0_loop0_loop0]
mark_loop planned.exposure.collect.Flow.collect_loop0 (iter self arena v v1 i i1 v2 v3 v4 i2 i3 i4
  i5 v5 v6 facts map root) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts map root) over
  (iter self) at self [budget.Meter.spend, planned.exposure.collect.Flow.body,
  planned.exposure.collect.Flow.collect_loop0_loop0]
mark_fun planned.exposure.collect.Flow.collects (self arena scopes facts map root) at self
  [planned.exposure.collect.Flow.collect_loop0]
mark_loop exposure.settle.Flow.propagate_loop (self «from» need i) fixed («from» need) over (self i)
  at self [budget.Meter.spend,exposure.settle.Flow.include]

private theorem solved_loop {c : Mark} : ∀ x : exposure.Flow, holds c x →
    Returns (fun z => z.2.2.2.2.2.2.2.2.2.max_work = c.work ∧ z.1 = c.levels)
      (exposure.settle.Flow.solve_loop x) := by
  apply exposure.settle.Flow.solve_loop.fixpoint_induct (motive := fun loop => ∀ x, holds c x →
    Returns (fun z => z.2.2.2.2.2.2.2.2.2.max_work = c.work ∧ z.1 = c.levels) (loop x))
  · frame_admissible
  intro loop ih x low z run
  dsimp only at run
  obtain ⟨⟨o,w⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact low
  | some job =>
    obtain ⟨k,n⟩ := job
    obtain ⟨⟨b,m⟩,paid,run⟩ := returned run
    have less := (@Kept.budget_Meter_spend c _ _ low.1).run _ paid
    cases b with
    | false => cases Result.ok_injective run; exact ⟨less,low.2⟩
    | true =>
      obtain ⟨y,step,run⟩ := returned run
      have next := (@Kept.exposure_settle_Flow_propagate_loop c k n {x with work := w, clock := m}
        _ ⟨less,low.2⟩).run y step
      exact ih y next z run

/-- The collection and its solution keep the limit of the work and the levels. -/
theorem solved_kept {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts}
    {map : overlay.Map} {root : Option graph.Instance} {x y z : exposure.Flow}
    (one : planned.exposure.collect.Flow.collects x g s facts map root = .ok y)
    (two : exposure.settle.Flow.solve y = .ok z) :
    z.clock.max_work = x.clock.max_work ∧ z.levels = x.levels := by
  have low := (@Kept.planned_exposure_collect_Flow_collects ⟨x.clock.max_work,x.levels⟩ x g s facts
    map root ⟨rfl,rfl⟩).run _ one
  unfold exposure.settle.Flow.solve at two
  obtain ⟨⟨l,v,v1,v2,i,i1,i2,i3,p,m⟩,loop,two⟩ := returned two
  cases Result.ok_injective two
  exact solved_loop y low _ loop

end RustM4.Configured.SourceCollecting
