import Proofs.M4.SourceScheduledReadingsSignLookup

/-! The queue of a settlement records stored owners only. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std Result katlang_kernel RustM2
open Access Access.Root

/-! ## The projection of every body and the end of a pass -/

sign_loop structure.queries.Facts.project_loop (self arena scopes changes nodes i) fixed (arena
  scopes nodes) over (self changes i) with (self scopes changes)
  [structure.queries.Facts.expression]

sign_fun structure.queries.Facts.project (self arena scopes id changes) with (self scopes changes)
  [structure.queries.Facts.reads,structure.queries.Facts.project_loop]

sign_fun structure.opens.Facts.open_namespace (self evidence changes) with (self changes)
  [structure.solve.Changes.observe]

sign_loop structure.opens.Facts.target_loop (steps self arena scopes changes current) fixed (arena
  scopes) over (steps self changes current) with (self scopes changes)
  [structure.opens.Facts.open_namespace]

sign_fun structure.opens.Facts.target (self arena scopes n changes) with (self scopes changes)
  [structure.opens.Facts.open_namespace,structure.opens.Facts.target_loop]

sign_loop structure.solve.project_final_loop0_loop0 (iter arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
  facts last) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) over (iter facts last) with (v
  facts last) [structure.opens.Facts.target]

sign_loop structure.solve.project_final_loop0 (iter arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts
  meter) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) over (iter facts meter) with (v facts)
  [structure.solve.Changes.new,structure.queries.Facts.project,
  structure.solve.project_final_loop0_loop0]

sign_fun structure.solve.project_final (arena scopes facts meter) with (scopes facts)
  [structure.solve.project_final_loop0]

sign_fun scope.Scopes.promote (self owner binding) with (self) []

sign_loop structure.inputs.Facts.publish_inputs_loop (iter arena scopes id) fixed (arena id) over
  (iter scopes) with (scopes) [scope.Scopes.promote]

sign_fun structure.inputs.Facts.publish_inputs (self arena scopes id) with (self scopes)
  [structure.inputs.Facts.publish_inputs_loop]

sign_fun structure.queries.Facts.set_endpoint (self arena id row «end») with (self)
  [structure.Facts.edit]

sign_loop structure.deferred.Facts.recover_opened_loop (iter self arena v v1 i i1 v2 v3 v4 i2 i3 i4
  i5 v5 v6) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) over (iter self) with (self v)
  [structure.Facts.edit,structure.queries.Facts.set_endpoint]

sign_fun structure.deferred.Facts.recover_opened (self arena scopes) with (self scopes)
  [structure.deferred.Facts.recover_opened_loop]

sign_fun scope.Scopes.exclude (self id «name») with (self) []

sign_loop structure.solve.finish_loop0_loop0 (iter scopes id) fixed (id) over (iter scopes) with
  (scopes) [scope.Scopes.exclude]

sign_loop structure.solve.finish_loop0_loop1 (iter scopes id) fixed (id) over (iter scopes) with
  (scopes) [scope.Scopes.exclude]

sign_loop structure.solve.finish_loop0 (arena scopes facts complete1 i) fixed (arena facts) over
  (scopes complete1 i) with (scopes facts) [structure.inputs.Facts.publish_inputs,
  structure.solve.finish_loop0_loop0,structure.solve.finish_loop0_loop1]

sign_fun structure.solve.finish (arena scopes facts meter) with (scopes facts)
  [structure.solve.project_final,structure.deferred.Facts.recover_opened,
  structure.solve.finish_loop0]

/-! ## The queue of a settlement -/

sign_loop structure.solve.visit_loop1 (path scopes facts q marks mode repeated) fixed (scopes
  repeated) over (path facts q marks mode) with (scopes facts) [structure.Facts.edit]

sign_fun structure.solve.visit (arena scopes facts q marks start mode) with (scopes facts)
  [structure.solve.visit_loop1]

sign_loop structure.solve.cycles_loop1 (iter arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts q mode
  marks) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 mode) over (iter facts q marks) with (v
  facts) [structure.solve.visit]

sign_fun structure.solve.cycles (arena scopes facts q mode) with (scopes facts)
  [structure.solve.cycles_loop1]

sign_loop structure.solve.Layers.keep_markers_loop (iter self arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5
  v5 v6 facts q) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) over (iter self facts q) with
  (self v facts) [structure.Facts.edit]

sign_fun structure.solve.Layers.keep_markers (self arena scopes facts q) with (self scopes facts)
  [structure.solve.Layers.keep_markers_loop]

sign_fun structure.queries.Facts.structural (self arena id changes) with (self changes)
  [structure.solve.Changes.observe]

sign_fun structure.queries.Facts.cycle_alternatives (self arena id row changes) with (self changes)
  [structure.solve.Changes.wait]

sign_fun structure.queries.Facts.destination (self arena id row formation changes) with (self
  changes) [structure.solve.Changes.wait,structure.queries.Facts.cycle_alternatives]

sign_fun structure.queries.Facts.extent (self arena id row changes) with (self changes)
  [structure.solve.Changes.wait]

sign_fun structure.queries.Facts.transport (self arena id formation changes) with (self changes)
  [structure.Facts.edit,structure.queries.Facts.set_endpoint,structure.queries.Facts.structural,
  structure.queries.Facts.destination,structure.queries.Facts.extent]

sign_fun structure.opens.Facts.captured (self scopes id «name» changes) with (self scopes changes)
  [structure.queries.may_gain_parameter]

sign_loop structure.opens.Facts.direct_row_loop1 (steps i i1 i2 n n1 n2 n3 v v1 b i3 i4 i5 i6 i7 o
  b1 arena scopes id changes last target wait current stopped) fixed (i i1 i2 n n1 n2 n3 v v1 b i3
  i4 i5 i6 i7 o b1 arena scopes id) over (steps changes last target wait current stopped) with (v1 o
  scopes changes) [structure.solve.Changes.observe]

sign_loop structure.opens.Facts.direct_row_loop3 (steps self arena scopes id changes last target
  wait current stopped) fixed (self arena scopes id) over (steps changes last target wait current
  stopped) with (self scopes changes) [structure.solve.Changes.observe]

sign_fun structure.opens.Facts.direct_row (self arena scopes id row changes) with (self scopes
  changes) [structure.solve.Changes.observe,structure.Facts.edit,
  structure.queries.may_gain_parameter,structure.opens.Facts.captured,
  structure.opens.Facts.direct_row_loop1,structure.opens.Facts.direct_row_loop3]

sign_fun structure.opens.Facts.direct_namespace (self arena scopes id changes) with (self scopes
  changes) [structure.Facts.edit,structure.opens.Facts.direct_row]

sign_loop structure.opens.Facts.providers_loop (iter self arena scopes id changes list seen closed)
  fixed (arena scopes id) over (iter self changes list seen closed) with (self scopes changes)
  [structure.opens.Facts.target]

sign_fun structure.opens.Facts.providers (self arena scopes id changes) with (self scopes changes)
  [structure.Facts.edit,structure.opens.Facts.providers_loop]

sign_loop structure.inputs.Facts.detect_loop (iter scopes id changes) fixed (id) over (iter scopes
  changes) with (scopes changes) [scope.Scopes.exclude]

sign_fun structure.inputs.Facts.detect (self arena scopes id changes) with (self scopes changes)
  [structure.Facts.edit,structure.inputs.Facts.publish_inputs,structure.inputs.Facts.detect_loop]

sign_fun structure.solve.Layers.step (self arena scopes facts id changes) with (self scopes facts
  changes) [structure.Facts.edit,structure.queries.Facts.project,structure.queries.Facts.transport,
  structure.opens.Facts.direct_namespace,structure.opens.Facts.providers,
  structure.inputs.Facts.detect]

sign_loop structure.solve.Queue.process_loop (scopes self arena layers facts meter) fixed (arena)
  over (scopes self layers facts meter) with (scopes layers facts) [structure.solve.Changes.new,
  structure.solve.Layers.step]

sign_fun structure.solve.Queue.process (self arena scopes layers facts meter) with (scopes layers
  facts) [structure.solve.Queue.process_loop]

end RustM4.Configured.SourceScheduledReadings
