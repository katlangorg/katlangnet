import Proofs.M4.SourceScheduledReadingsSignQueue
import Proofs.M4.SourceScheduledReadingsSignAgree

/-! A whole settlement records stored owners only. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std Result katlang_kernel RustM2
open Access Access.Root

/-! ## The rounds of the solver -/

set_option maxHeartbeats 1600000 in
sign_loop structure.solve.run_loop0 (arena scopes facts layers meter count q) fixed (arena count)
  over (scopes facts layers meter q) with (scopes facts layers) [structure.solve.cycles,
  structure.solve.Layers.keep_markers,structure.solve.Queue.process_loop,
  structure.solve.Queue.process,structure.agreement.observe]

sign_fun structure.solve.run (arena scopes facts layers meter) with (scopes facts layers)
  [structure.Facts.extend,structure.solve.finish,structure.solve.run_loop0]

/-! ## The whole settlement -/

sign_fun structure.inputs.Facts.reorder_inputs (self arena scopes id) with (self scopes)
  [structure.Facts.edit]

sign_loop structure.order.Facts.order_loop (iter self arena scopes) fixed (arena scopes) over (iter
  self) with (self scopes) []

sign_fun structure.order.Facts.order (self arena scopes id) with (self scopes)
  [structure.Facts.edit,structure.inputs.Facts.reorder_inputs,structure.order.Facts.order_loop]

sign_loop structure.order.Facts.order_inputs_loop0_loop0 (iter self arena) fixed (arena) over (iter
  self) with (self) []

sign_loop structure.order.Facts.order_inputs_loop0 (iter self arena) fixed (arena) over (iter self)
  with (self) [structure.order.Facts.order_inputs_loop0_loop0]

sign_loop structure.order.Facts.order_inputs_loop1 (iter self arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5
  v5 v6) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) over (iter self) with (self v)
  [structure.order.Facts.order]

sign_loop structure.order.Facts.order_inputs_loop2 (self arena scopes i) fixed (self arena) over
  (scopes i) with (self scopes) [structure.inputs.Facts.publish_inputs]

sign_fun structure.order.Facts.order_inputs (self arena scopes) with (self scopes)
  [structure.order.Facts.order_inputs_loop0,structure.order.Facts.order_inputs_loop1,
  structure.order.Facts.order_inputs_loop2]

sign_loop structure.deferred.Facts.opened_verdicts_loop (self arena scopes i) fixed (self arena)
  over (scopes i) with (self scopes) []

sign_fun structure.deferred.Facts.opened_verdicts (self arena scopes) with (self scopes)
  [structure.deferred.Facts.opened_verdicts_loop]

sign_fun structure.settle (arena scopes facts layers meter) with (scopes facts layers)
  [structure.Facts.extend,structure.solve.run,structure.order.Facts.order_inputs,
  structure.deferred.Facts.opened_verdicts]

end RustM4.Configured.SourceScheduledReadings
