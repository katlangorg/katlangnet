import Proofs.M4.SourceScheduledReadingsHush

/-! A selection leaves bodies and rows alone. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel

set_option maxHeartbeats 1000000

/-! ## The lists of a selection leave bodies and rows alone -/

quiet_fun signature.shapes.replace (arena list i b) at arena []
quiet_loop signature.shapes.vote_loop (arena list i) fixed (list) over (arena i) at arena
  [signature.shapes.replace]
quiet_fun signature.shapes.vote (arena list) at arena [signature.shapes.vote_loop]
quiet_fun signature.lists.Lists.view (self arena map read list) at arena [graph.Graph.signature,
  signature.shapes.vote_loop,signature.shapes.vote]
quiet_fun signature.replay.Replay.list (self arena map system read) at arena
  [signature.lists.Lists.view]
quiet_loop signature.replay.Replay.lifts_loop (iter self arena map system meter out seen) fixed (map
  system) over (iter self arena meter out seen) at arena [signature.replay.Replay.list]
quiet_fun signature.replay.Replay.lifts (self arena map system k meter) at arena
  [signature.replay.Replay.lifts_loop]
quiet_fun signature.origins.Component.changes (self arena keys) at arena [graph.Graph.signature]
quiet_fun signature.origins.nested.finish (arena changes copies id meter) at arena
  [graph.Graph.signature]
quiet_loop signature.origins.nested.replaced_loop0 (work arena changes meter copies visited) fixed
  (changes) over (work arena meter copies visited) at arena [signature.origins.nested.finish]
quiet_fun signature.origins.nested.replaced (arena list changes meter) at arena
  [signature.origins.nested.replaced_loop0]
quiet_loop signature.replay.Replay.seal_loop0 (iter self arena map system meter work) fixed (map
  system) over (iter self arena meter work) at arena [signature.replay.Replay.lifts]
quiet_loop signature.replay.Replay.seal_loop1 (iter self arena meter changes) fixed (changes) over
  (iter self arena meter) at arena [signature.origins.nested.replaced]
quiet_fun signature.replay.Replay.seal (self arena map system keys meter) at arena
  [signature.origins.Component.changes,signature.replay.Replay.seal_loop0,
  signature.replay.Replay.seal_loop1]
quiet_loop signature.shapes.recover_loop (arena patterns seen i) fixed (patterns) over (arena seen
  i) at arena [signature.shapes.replace]
quiet_fun signature.shapes.recover (arena patterns) at arena [signature.shapes.recover_loop]
quiet_fun signature.shapes.recovered (arena list) at arena [graph.Graph.signature,
  signature.shapes.recover_loop,signature.shapes.recover]
quiet_fun signature.shapes.put (arena parent p) at arena []
quiet_fun signature.shapes.Composition.item (self arena scopes p parent) at arena
  [graph.Graph.signature,signature.shapes.put]
quiet_loop signature.shapes.Composition.merge_loop (self arena scopes) fixed (scopes) over (self
  arena) at arena [signature.shapes.put,signature.shapes.Composition.item]
quiet_fun signature.shapes.Composition.merge (self arena scopes source) at arena
  [signature.shapes.Composition.merge_loop]
quiet_loop signature.shapes.merged_loop (iter arena scopes merge) fixed (scopes) over (iter arena
  merge) at arena [signature.shapes.Composition.merge]
quiet_fun signature.shapes.merged (arena scopes lists taken) at arena [graph.Graph.signature,
  signature.shapes.merged_loop]
quiet_fun signature.lists.Lists.part (self arena scopes list names) at arena
  [signature.shapes.merged]
quiet_fun signature.lists.Lists.tail (self arena scopes lifts) at arena [signature.shapes.merged]
quiet_fun signature.lists.Lists.compose (self arena scopes eq lifts) at arena
  [graph.Graph.signature,signature.shapes.merged,signature.lists.Lists.part,
  signature.lists.Lists.tail]
quiet_fun signature.lists.Lists.complete (self arena scopes eq lifts meter) at arena
  [graph.Graph.signature,signature.shapes.recovered,signature.lists.Lists.compose]
quiet_loop signature.replay.Replay.step_loop (iter self arena scopes map system meter next) fixed
  (scopes map system) over (iter self arena meter next) at arena [signature.replay.Replay.lifts,
  signature.lists.Lists.complete]
quiet_fun signature.replay.Replay.step (self arena scopes map system keys meter) at arena
  [signature.replay.Replay.step_loop]
quiet_loop signature.replay.Replay.settle_loop (self arena scopes map system keys meter settled)
  fixed (scopes map system keys) over (self arena meter settled) at arena
  [signature.replay.Replay.step]
quiet_fun signature.replay.Replay.settle (self arena scopes map system keys meter) at arena
  [signature.replay.Replay.settle_loop]
quiet_fun signature.replay.Replay.group (self arena scopes map system keys meter) at arena
  [signature.replay.Replay.seal,signature.replay.Replay.step,signature.replay.Replay.settle_loop,
  signature.replay.Replay.settle]
quiet_loop signature.replay.Replay.unit_loop (iter self arena scopes map system meter) fixed (scopes
  map system) over (iter self arena meter) at arena [signature.replay.Replay.group]
quiet_fun signature.replay.Replay.unit (self arena scopes map system keys meter) at arena
  [signature.replay.Replay.unit_loop]
quiet_loop signature.replay.resolve_loop1 (iter arena scopes map b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2
  v8 v9 v10 v11 i3 i4 o meter replay) fixed (scopes map b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10
  v11 i3 i4 o) over (iter arena meter replay) at arena [signature.replay.Replay.unit]
quiet_fun signature.replay.resolve (arena scopes map selection meter) at arena
  [signature.replay.resolve_loop1]
quiet_fun signature.prepare_rewrite (arena scopes facts map result meter) at arena
  [signature.replay.resolve]

/-! ## The rounds of a selection leave bodies and rows alone -/

quiet_fun signature.shapes.Composition.new (arena eq) at arena [graph.Graph.signature]
quiet_loop signature.shapes.compose_loop (iter arena scopes merged) fixed (scopes) over (iter arena
  merged) at arena [signature.shapes.Composition.merge]
quiet_fun signature.shapes.compose (arena scopes eq lifted) at arena [graph.Graph.signature,
  signature.shapes.recover_loop,signature.shapes.recover,signature.shapes.Composition.new,
  signature.shapes.compose_loop]
quiet_fun signature.rounds.Reading.equation (self arena scopes system key meter) at arena
  [signature.shapes.compose]
quiet_loop signature.rounds.Reading.step_loop (iter o v v1 v2 v3 i i1 arena scopes system meter
  next) fixed (o v v1 v2 v3 i i1 scopes system) over (iter arena meter next) at arena
  [signature.rounds.Reading.equation]
quiet_fun signature.rounds.Reading.step (self arena scopes system keys meter) at arena
  [signature.rounds.Reading.step_loop]
quiet_loop signature.rounds.Reading.settle_loop (self arena scopes system keys meter saved age
  width) fixed (scopes system keys) over (self arena meter saved age width) at arena
  [signature.rounds.Reading.step]
quiet_fun signature.rounds.Reading.settle (self arena scopes system keys meter) at arena
  [signature.rounds.Reading.settle_loop]
quiet_fun signature.rounds.Reading.component (self arena scopes system keys recursive meter) at
  arena [signature.rounds.Reading.step,signature.rounds.Reading.settle]
quiet_loop signature.rounds.Reading.classify_loop (iter self arena scopes system meter v i) fixed
  (scopes system v i) over (iter self arena meter) at arena [signature.rounds.Reading.component]
quiet_fun signature.rounds.Reading.classify (self arena scopes system domain meter) at arena
  [signature.rounds.Reading.classify_loop]
quiet_loop signature.search.Domain.step_loop (frontier i v v1 arena scopes system state meter width)
  fixed (i v v1 scopes system width) over (frontier arena state meter) at arena
  [signature.rounds.Reading.classify]
quiet_fun signature.search.Domain.step (self arena scopes system state meter frontier) at arena
  [signature.search.Domain.step_loop]
quiet_loop signature.search.Domain.support_loop (frontier self arena scopes system state meter
  assigned verdict) fixed (self scopes system assigned) over (frontier arena state meter verdict) at
  arena [signature.search.Domain.step]
quiet_fun signature.search.Domain.support (self arena scopes system state meter assigned) at arena
  [signature.search.Domain.support_loop]
quiet_loop signature.search.Domain.enumerate_loop (frontier i v v1 arena scopes system state meter
  rule) fixed (i v v1 scopes system) over (frontier arena state meter rule) at arena
  [signature.search.Domain.step,signature.search.Domain.support]
quiet_fun signature.search.Domain.enumerate (self arena scopes system state meter rule) at arena
  [signature.search.Domain.enumerate_loop]
quiet_fun signature.search.Domain.solve (self arena scopes system state meter) at arena
  [signature.search.Domain.enumerate]
quiet_fun signature.select.Domain.search (self arena scopes system state meter) at arena
  [signature.rounds.Reading.classify,signature.search.Domain.solve]

/-! ## A selection leaves bodies and rows alone -/

quiet_fun signature.select.Selection.region (self arena scopes state groups parts meter) at arena
  [signature.select.Domain.search]
quiet_fun signature.select.Selection.joint (self arena scopes state groups region meter) at arena
  [signature.select.Selection.region]
quiet_fun signature.select.Selection.local (self arena scopes state keys meter) at arena
  [signature.rounds.Reading.component,signature.rounds.Reading.classify,
  signature.select.Domain.search]
quiet_loop signature.select.Selection.unit_loop0 (self arena scopes state meter groups regions i)
  fixed (scopes groups) over (self arena state meter regions i) at arena
  [signature.select.Selection.local]
quiet_loop signature.select.Selection.unit_loop1 (iter self arena scopes state meter groups) fixed
  (scopes groups) over (iter self arena state meter) at arena [signature.select.Selection.joint]
quiet_fun signature.select.Selection.unit (self arena scopes state keys meter) at arena
  [signature.select.Selection.unit_loop0,signature.select.Selection.unit_loop1]
quiet_loop signature.select.Selection.select_loop1 (self arena scopes facts map meter known state
  order turn) fixed (scopes facts map known order) over (self arena meter state turn) at arena
  [signature.select.Selection.unit]
quiet_fun signature.select.Selection.select (self arena scopes facts map meter) at arena
  [signature.select.Selection.select_loop1]
quiet_loop signature.equations.Ballot.result_loop (iter arena names out) fixed (arena) over (iter
  names out) at arena [graph.Graph.signature]
quiet_fun signature.equations.Ballot.result (self arena system) at arena
  [signature.equations.Ballot.result_loop]
quiet_fun signature.equations.family (arena system id) at arena [signature.equations.Ballot.result]
quiet_fun signature.equations.System.register (self arena facts id) at arena
  [signature.equations.family]
quiet_loop signature.equations.System.declare_loop1 (iter self arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5
  v5 v6 facts) fixed (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts) over (iter self arena) at arena
  [signature.equations.System.register]
quiet_fun signature.equations.System.declare (self arena scopes facts) at arena
  [signature.equations.System.declare_loop1]
quiet_fun signature.equations.System.analyze (self arena scopes facts meter) at arena
  [signature.equations.System.declare]
quiet_fun signature.complete (arena scopes facts map result meter) at arena
  [signature.prepare_rewrite,signature.select.Selection.select,signature.equations.System.analyze]

end RustM4.Configured.SourceScheduledReadings
