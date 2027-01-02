import Proofs.M4.SourceScheduledReadingsLimit
import Proofs.M4.BodyFrame

/-! No function of the exposure changes the work limit of its meter. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel

set_option maxHeartbeats 1000000

/-! ## The derivation of the exposure keeps the limit of its meter -/

limit_fun exposure.settle.Flow.key (self need) at self []
limit_fun exposure.settle.Flow.include (self slot need) at self [budget.Meter.allocate,
  exposure.settle.Flow.key]
limit_loop exposure.collect.Flow.parameter_loop (current self arena scopes reader «name») fixed
  (arena scopes reader «name») over (current self) at self [budget.Meter.read,
  exposure.settle.Flow.include]
limit_fun exposure.collect.Flow.parameter (self arena scopes site reader «name») at self
  [exposure.collect.Flow.parameter_loop]
limit_fun exposure.Flow.edge (self «from» reader) at self [budget.Meter.spend]
limit_fun exposure.Flow.slot (self filter) at self []
limit_fun exposure.collect.Flow.bundle (self arena site reader rows work) at self [budget.Meter.spend,
  exposure.Flow.edge,exposure.Flow.slot]
limit_loop exposure.collect.Flow.descend_loop0 (i self arena reader n work) fixed
  (arena reader n) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop1 (i self arena reader n b work) fixed
  (arena reader n b) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop2 (i self arena reader b work) fixed
  (arena reader b) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop3 (i self arena reader work) fixed
  (arena reader) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop4 (i self arena reader n work) fixed
  (arena reader n) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop5 (i self arena reader n work) fixed
  (arena reader n) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop6 (i self arena reader work) fixed
  (arena reader) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop7 (i self arena reader n i1 i2 work) fixed
  (arena reader n i1 i2) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop8 (i self arena reader n n1 o o1 n2 work) fixed
  (arena reader n n1 o o1 n2) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop9 (i self arena reader n o work) fixed
  (arena reader n o) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop10 (i self arena reader k n work) fixed
  (arena reader k n) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop11 (i self arena reader k n n1 work) fixed
  (arena reader k n n1) over (i self work) at self [budget.Meter.spend]
limit_loop exposure.collect.Flow.descend_loop12 (i self arena reader n c work) fixed
  (arena reader n c) over (i self work) at self [budget.Meter.spend]
limit_fun exposure.collect.Flow.descend (self arena site reader term work) at self [exposure.Flow.edge,
  exposure.collect.Flow.bundle,
  exposure.collect.Flow.descend_loop0,exposure.collect.Flow.descend_loop1,
  exposure.collect.Flow.descend_loop2,exposure.collect.Flow.descend_loop3,
  exposure.collect.Flow.descend_loop4,exposure.collect.Flow.descend_loop5,
  exposure.collect.Flow.descend_loop6,exposure.collect.Flow.descend_loop7,
  exposure.collect.Flow.descend_loop8,exposure.collect.Flow.descend_loop9,
  exposure.collect.Flow.descend_loop10,exposure.collect.Flow.descend_loop11,
  exposure.collect.Flow.descend_loop12]
limit_fun exposure.Flow.read (self arena m reader) at self [exposure.Flow.edge]
limit_fun exposure.paths.Flow.crossing (self arena id reader mode) at self [exposure.Flow.edge]
limit_loop exposure.paths.Flow.opened_name_loop (current self arena scopes reader through m) fixed
  (arena scopes reader through m) over (current self) at self [budget.Meter.read,exposure.Flow.edge,
  exposure.Flow.read]
limit_fun exposure.paths.Flow.opened_name (self arena scopes site reader selected) at self
  [exposure.paths.Flow.opened_name_loop]
limit_loop exposure.paths.Flow.trail_loop0 (self arena scopes facts map site reader mode cursor
  cross) fixed (arena scopes facts map site reader mode) over (self cursor cross) at self
  [budget.Meter.read,exposure.Flow.read,exposure.paths.Flow.crossing,
  exposure.paths.Flow.opened_name]

/-! ## The walks over paths, rows and refusals keep the limit of their meter -/

limit_loop exposure.paths.Flow.trail_loop1 (self arena scopes facts map site reader mode cursor
  cross) fixed (arena scopes facts map site reader mode) over (self cursor cross) at self
  [budget.Meter.read,exposure.Flow.read,exposure.paths.Flow.crossing,
  exposure.paths.Flow.opened_name]
limit_fun exposure.paths.Flow.trail (self arena scopes facts map site reader n mode) at self
  [exposure.Flow.edge,exposure.paths.Flow.trail_loop0,exposure.paths.Flow.trail_loop1]
limit_fun exposure.paths.Flow.path (self arena scopes facts map «at» n) at self
  [exposure.paths.Flow.trail]
limit_loop exposure.collect.Flow.expression_loop (work self arena scopes facts map site) fixed
  (arena scopes facts map site) over (work self) at self [budget.Meter.spend,
  exposure.collect.Flow.parameter_loop,exposure.collect.Flow.parameter,exposure.collect.Flow.bundle,
  exposure.collect.Flow.descend,exposure.Flow.read,exposure.paths.Flow.opened_name,
  exposure.paths.Flow.path]
limit_fun exposure.collect.Flow.expression (self arena scopes facts map «at» n) at self
  [exposure.collect.Flow.expression_loop]
limit_fun structure.solve.Changes.settle (self meter) at meter [budget.Meter.allocate,budget.Meter.read]
limit_fun structure.queries.Facts.finished (self arena scopes site «name» meter) at meter
  [structure.solve.Changes.settle]
limit_fun exposure.refused.Flow.value (self arena scopes «at» «name» found) at self
  [exposure.settle.Flow.include,exposure.Flow.read,exposure.paths.Flow.opened_name]
limit_fun exposure.refused.Flow.name (self arena scopes facts «at» «name») at self
  [structure.queries.Facts.finished,exposure.refused.Flow.value]
limit_fun exposure.refused.Flow.written (self arena scopes facts «at» «name») at self
  [exposure.Flow.read,exposure.refused.Flow.name]
limit_loop exposure.refused.Flow.steps_loop (steps self arena scopes facts «at» block place last
  navigated) fixed (arena scopes facts block) over (steps self «at» place last navigated) at self
  [exposure.Flow.read,exposure.paths.Flow.crossing,exposure.refused.Flow.written]
limit_fun exposure.refused.Flow.steps (self arena scopes facts «at» head steps) at self
  [structure.queries.Facts.finished,exposure.refused.Flow.value,exposure.refused.Flow.steps_loop]
limit_loop exposure.refused.Flow.refused_loop (work self arena scopes facts i) fixed (arena scopes
  facts i) over (work self) at self [budget.Meter.spend,exposure.collect.Flow.bundle,
  exposure.collect.Flow.descend,exposure.refused.Flow.name,exposure.refused.Flow.written,
  exposure.refused.Flow.steps]
limit_fun exposure.refused.Flow.refused (self arena scopes facts id target) at self
  [exposure.refused.Flow.refused_loop]
limit_loop exposure.paths.Flow.opens_loop0 (iter self arena scopes facts map id) fixed (arena scopes
  facts map id) over (iter self) at self [exposure.paths.Flow.trail,exposure.refused.Flow.refused]
limit_fun exposure.paths.Flow.opens (self arena scopes facts map id) at self
  [exposure.paths.Flow.opens_loop0]
limit_fun exposure.paths.Flow.reference (self arena scopes facts map id target) at self
  [exposure.paths.Flow.trail]
limit_loop exposure.collect.Flow.body_loop0 (iter self arena scopes facts map i root i1) fixed
  (arena scopes facts map i i1) over (iter self root) at self [exposure.Flow.edge,
  budget.Meter.spend,exposure.Flow.slot,exposure.collect.Flow.expression]

/-! ## The passes over one body, and the whole derivation -/

limit_loop exposure.collect.Flow.body_loop3 (iter self i) fixed (i) over (iter self) at self
  [exposure.Flow.edge]

/-- Every other copy of the row loop is the first one. -/
theorem Limit.exposure_collect_Flow_body : ∀ self arena scopes facts map id root, Fixed (bill self)
    (exposure.collect.Flow.body self arena scopes facts map id root) := by
  intro self arena scopes facts map id root
  exact Access.Root.body_frame (P := fun x r => Fixed (bill x) r) (fun h => .skip' h)
    (fun first tail => .step first fun a same => (tail a).cast same) (fun x => .ok x (.refl _))
    (fun x m => exposure_Flow_read x arena m id)
    (fun x _ => exposure_paths_Flow_opens x arena scopes facts map id)
    (fun x it _ => exposure_collect_Flow_body_loop0 _ _ _ _ _ _ it x root)
    (fun x it => exposure_collect_Flow_body_loop3 _ it x)
    (fun x n _ => exposure_collect_Flow_expression x arena scopes facts map (id,id) n)
    (fun x n => exposure_paths_Flow_reference x arena scopes facts map id n) self

limit_loop exposure.collect.Flow.collect_loop0_loop0_loop0 (iter self arena v v1 i i1 v2 v3 v4 i2 i3
  i4 i5 v5 v6 facts map id holder) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts map id
  holder) over (iter self) at self [exposure.collect.Flow.expression]
limit_loop exposure.collect.Flow.collect_loop0_loop0 (iter self arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5
  v5 v6 facts map id) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts map id) over (iter
  self) at self [exposure.collect.Flow.collect_loop0_loop0_loop0]
limit_loop exposure.collect.Flow.collect_loop0 (iter self arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
  facts map root) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts map root) over (iter self)
  at self [budget.Meter.spend,exposure.collect.Flow.body,exposure.collect.Flow.collect_loop0_loop0]
limit_fun exposure.collect.Flow.collect (self arena scopes facts map root) at self
  [exposure.collect.Flow.collect_loop0]
limit_fun exposure.published.Flow.taken (self slot) at self []
limit_fun exposure.published.Flow.keep (self id solved) at self [exposure.published.Flow.taken]
limit_loop exposure.published.Flow.save_loop1_loop0 (iter self v i n v1 v2 v3 v4 v5 v6 solved) fixed
  (v i n v1 v2 v3 v4 v5 v6) over (iter self solved) at self [exposure.published.Flow.keep]
limit_loop exposure.published.Flow.save_loop1 (iter self v i n v1 v2 v3 v4 v5 v6 solved) fixed (v i
  n v1 v2 v3 v4 v5 v6) over (iter self solved) at self [exposure.published.Flow.keep,
  exposure.published.Flow.save_loop1_loop0]
limit_fun exposure.published.Flow.save (self arena scopes solved) at self
  [exposure.published.Flow.save_loop1]
limit_loop exposure.settle.Flow.propagate_loop (self «from» need i) fixed («from» need) over
  (self i) at self [budget.Meter.spend,exposure.settle.Flow.include]
limit_fun exposure.settle.Flow.propagate (self «from» need) at self
  [exposure.settle.Flow.propagate_loop]
limit_loop exposure.settle.Flow.solve_loop (self) fixed () over (self) at self [budget.Meter.spend,
  exposure.settle.Flow.propagate_loop,exposure.settle.Flow.propagate]
limit_fun exposure.settle.Flow.solve (self) at self [exposure.settle.Flow.solve_loop]
limit_loop exposure.Flow.new_loop0 (iter flow) fixed () over (iter flow) at flow
  [exposure.Flow.slot]
limit_loop exposure.Flow.new_loop1 (iter flow) fixed () over (iter flow) at flow
  [exposure.Flow.slot]
limit_fun exposure.Flow.new (arena scopes clock) at clock [exposure.Flow.new_loop0,
  exposure.Flow.new_loop1]
limit_fun exposure.derive (arena scopes facts map root selected clock) at clock
  [exposure.collect.Flow.collect,exposure.published.Flow.save,exposure.settle.Flow.solve,
  exposure.Flow.new]

end RustM4.Configured.SourceScheduledReadings
