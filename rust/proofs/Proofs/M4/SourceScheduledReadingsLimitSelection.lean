import Proofs.M4.SourceScheduledReadingsLimitExposure

/-! No function of a selection changes the work limit of its meter. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel

set_option maxHeartbeats 1000000

/-! ## The replay of a selection keeps the limit of its meter -/

limit_loop signature.seal.Selection.seal_loop (b s v i t i1 v1 v2 v3 v4 i2 i3 o arena scopes meter
  i4) fixed (b s i t i1 v1 v2 v3 v4 i2 i3 o arena scopes) over (v meter i4) at meter
  [budget.Meter.allocate]
limit_fun signature.seal.Selection.seal (self arena scopes meter) at meter
  [signature.seal.Selection.seal_loop]
limit_loop signature.roles.potential.demands_loop1 (arena scopes facts map meter cursor) fixed
  (arena scopes facts map) over (meter cursor) at meter [budget.Meter.spend]
limit_fun signature.roles.potential.demands (arena scopes facts map id meter) at meter
  [signature.roles.potential.demands_loop1]
limit_loop signature.roles.potential.Potential.new_loop1 (arena b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2
  v8 v9 v10 v11 i3 i4 o scopes facts map meter result i5) fixed (arena b v v1 i v2 v3 v4 v5 v6 v7 i1
  t i2 v8 v9 v10 v11 i3 i4 o scopes facts map) over (meter result i5) at meter
  [signature.roles.potential.demands]
limit_fun signature.roles.potential.Potential.new (arena choices scopes facts map meter) at meter
  [signature.roles.potential.Potential.new_loop1]
limit_fun signature.roles.markers.Selection.marked (self arena scopes facts map meter) at meter
  [budget.Meter.spend,signature.roles.potential.Potential.new]
limit_loop signature.replay.Replay.lifts_loop (iter self arena map system meter out seen) fixed (map
  system) over (iter self arena meter out seen) at meter [budget.Meter.read]
limit_fun signature.replay.Replay.lifts (self arena map system k meter) at meter
  [signature.replay.Replay.lifts_loop]
limit_fun signature.origins.Roots.add (self root meter) at meter [budget.Meter.spend]
limit_loop signature.origins.Roots.expand_loop (iter self meter) fixed () over (iter self meter) at
  meter [signature.origins.Roots.add]
limit_fun signature.origins.Roots.expand (self root previous meter) at meter
  [signature.origins.Roots.add,signature.origins.Roots.expand_loop]
limit_loop signature.origins.Component.expand_loop (self i earlier roots queue meter j) fixed (self
  i earlier) over (roots queue meter j) at meter [signature.origins.Roots.expand]
limit_fun signature.origins.Component.expand (self i earlier roots queue meter) at meter
  [signature.origins.Component.expand_loop]
limit_loop signature.origins.Component.roots_loop1 (self earlier meter roots queue seen next) fixed
  (self earlier) over (meter roots queue seen next) at meter [budget.Meter.spend,
  signature.origins.Component.expand_loop,signature.origins.Component.expand]
limit_fun signature.origins.Component.roots (self path offset earlier meter) at meter
  [signature.origins.Component.roots_loop1]
limit_fun signature.origins.Component.cycle (self current path offset cycles meter) at meter
  [signature.origins.Component.roots]
limit_loop signature.origins.Component.trace_loop (self path cycles meter visited i) fixed (self
  cycles meter) over (path visited i) at meter [budget.Meter.stop,signature.origins.Component.cycle]
limit_fun signature.origins.Component.trace (self start path cycles meter) at meter
  [signature.origins.Component.trace_loop]
limit_loop signature.origins.Component.derive_loop (self cycles meter i) fixed () over (self cycles
  meter i) at meter [signature.origins.Component.trace]
limit_fun signature.origins.Component.derive (self cycles meter) at meter
  [signature.origins.Component.derive_loop]
limit_loop signature.origins.Component.providers_loop (iter i arena dir system meter edges «name»)
  fixed (i arena dir system «name») over (iter meter edges) at meter [budget.Meter.read]
limit_fun signature.origins.Component.providers (self arena dir system index meter) at meter
  [signature.origins.Component.providers_loop]
limit_loop signature.origins.Component.link_loop (self arena dir system meter i) fixed (arena dir
  system) over (self meter i) at meter [budget.Meter.allocate,signature.origins.Component.providers]
limit_fun signature.origins.Component.link (self arena dir system meter) at meter
  [signature.origins.Component.link_loop]
limit_loop signature.origins.Directory.visit_loop (arena i i1 meter work) fixed (arena i1) over (i
  meter work) at meter [budget.Meter.allocate]
limit_fun signature.origins.Directory.visit (self arena patterns meter) at meter
  [signature.origins.Directory.visit_loop]
limit_loop signature.origins.Component.add_loop0 (iter arena dir meter) fixed (arena) over (iter dir
  meter) at meter [signature.origins.Directory.visit]
limit_loop signature.origins.Component.add_loop1 (arena i v dir meter k own position work)
  fixed (arena dir k own position) over (i v meter work) at meter [budget.Meter.allocate]
limit_fun signature.origins.Component.add (self arena dir member lifts meter) at meter
  [signature.origins.Directory.visit,signature.origins.Component.add_loop0,
  signature.origins.Component.add_loop1]
limit_fun signature.origins.nested.finish (arena changes copies id meter) at meter
  [budget.Meter.allocate]
limit_loop signature.origins.nested.replaced_loop0 (work arena changes meter copies visited) fixed
  (changes) over (work arena meter copies visited) at meter [budget.Meter.read,
  signature.origins.nested.finish]
limit_fun signature.origins.nested.replaced (arena list changes meter) at meter
  [signature.origins.nested.replaced_loop0]
limit_loop signature.replay.Replay.seal_loop0 (iter self arena map system meter work) fixed (map
  system) over (iter self arena meter work) at meter [signature.replay.Replay.lifts,
  signature.origins.Component.add]
limit_loop signature.replay.Replay.seal_loop1 (iter self arena meter changes) fixed (changes) over
  (iter self arena meter) at meter [signature.origins.nested.replaced]
limit_fun signature.replay.Replay.seal (self arena map system keys meter) at meter
  [budget.Meter.allocate,signature.origins.Component.derive,signature.origins.Component.link,
  signature.replay.Replay.seal_loop0,signature.replay.Replay.seal_loop1]
limit_fun signature.lists.Lists.complete (self arena scopes eq lifts meter) at meter
  [budget.Meter.allocate]
limit_loop signature.replay.Replay.step_loop (iter self arena scopes map system meter next) fixed
  (scopes map system) over (iter self arena meter next) at meter [budget.Meter.spend,budget.Meter.allocate,
  signature.replay.Replay.lifts,signature.lists.Lists.complete]
limit_fun signature.replay.Replay.step (self arena scopes map system keys meter) at meter
  [signature.replay.Replay.step_loop]
limit_loop signature.replay.Replay.settle_loop (self arena scopes map system keys meter settled)
  fixed (scopes map system keys) over (self arena meter settled) at meter
  [signature.replay.Replay.step]
limit_fun signature.replay.Replay.settle (self arena scopes map system keys meter) at meter
  [signature.replay.Replay.settle_loop]
limit_fun signature.replay.Replay.group (self arena scopes map system keys meter) at meter
  [signature.replay.Replay.seal,signature.replay.Replay.step,signature.replay.Replay.settle_loop,
  signature.replay.Replay.settle]
limit_loop signature.replay.Replay.unit_loop (iter self arena scopes map system meter) fixed (scopes
  map system) over (iter self arena meter) at meter [budget.Meter.spend,
  signature.replay.Replay.group]
limit_fun signature.replay.Replay.unit (self arena scopes map system keys meter) at meter
  [signature.replay.Replay.unit_loop]
limit_loop signature.replay.resolve_loop1 (iter arena scopes map b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2
  v8 v9 v10 v11 i3 i4 o meter replay) fixed (scopes map b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10
  v11 i3 i4 o) over (iter arena meter replay) at meter [signature.replay.Replay.unit]
limit_fun signature.replay.Replay.publish (self arena selection meter) at meter [budget.Meter.stop]
limit_fun signature.replay.resolve (arena scopes map selection meter) at meter
  [signature.replay.resolve_loop1,signature.replay.Replay.publish]

/-! ## The equations of a selection keep the limit of their meter -/

limit_loop scope.Scopes.supplies_loop (arena self owner meter cursor) fixed (arena self owner) over
  (meter cursor) at meter [budget.Meter.read]
limit_fun scope.Scopes.supplies (self arena owner ps meter) at meter [scope.Scopes.supplies_loop]
limit_fun signature.roles.Selection.blocks (self arena refs n meter) at meter [scope.Scopes.supplies]
limit_fun signature.roles.Selection.lifts (self arena refs n meter) at meter
  [signature.roles.Selection.blocks]
limit_fun signature.roles.Selection.breaks_positions (self arena refs n slot meter) at meter
  [signature.roles.Selection.lifts]
limit_fun signature.roles.Selection.receiver_known (self arena refs n slot unsure meter) at meter
  [signature.roles.Selection.breaks_positions]
limit_fun signature.roles.Selection.edge (self arena refs n receiver call meter) at meter
  [signature.roles.Selection.receiver_known]
limit_fun signature.roles.Selection.visit (self arena refs n slot stack meter) at meter
  [signature.roles.Selection.blocks,signature.roles.Selection.edge]
limit_loop signature.roles.Selection.walk_loop (pending self arena s f m order meter) fixed (arena s
  f m) over (pending self order meter) at meter [signature.roles.Selection.breaks_positions,
  signature.roles.Selection.visit]
limit_fun signature.roles.Selection.walk (self arena around start order meter) at meter
  [signature.roles.Selection.walk_loop]
limit_loop signature.equations.Selection.references_loop0 (self arena scopes facts map id meter
  order index) fixed (arena scopes facts map id) over (self meter order index) at meter
  [signature.roles.Selection.walk]
limit_fun signature.equations.Selection.references (self arena scopes facts map id meter) at meter
  [signature.equations.Selection.references_loop0]
limit_loop signature.equations.Selection.close_loop (self arena scopes facts map meter i) fixed
  (arena scopes facts map) over (self meter i) at meter [signature.equations.Selection.references]
limit_fun signature.equations.Selection.close (self arena scopes facts map meter) at meter
  [signature.equations.Selection.close_loop]
limit_loop signature.bundles.Selection.arrange_loop (map self arena scopes meter table seen walk)
  fixed (map self arena scopes) over (meter table seen walk) at meter [budget.Meter.read]
limit_fun signature.bundles.Selection.arrange (self arena scopes map meter) at meter
  [signature.bundles.Selection.arrange_loop]
limit_fun signature.prepare_rewrite (arena scopes facts map result meter) at meter
  [signature.seal.Selection.seal,signature.roles.markers.Selection.marked,signature.replay.resolve,
  signature.equations.Selection.close,signature.bundles.Selection.arrange]

/-! ## The search for a selection keeps the limit of its meter -/

limit_loop signature.rounds.Reading.demands_loop (iter self arena meter lifted seen) fixed (self
  arena) over (iter meter lifted seen) at meter [budget.Meter.read]
limit_fun signature.rounds.Reading.demands (self arena reads meter) at meter
  [signature.rounds.Reading.demands_loop]
limit_fun signature.rounds.Reading.equation (self arena scopes system key meter) at meter
  [budget.Meter.allocate,budget.Meter.spend,signature.rounds.Reading.demands]
limit_loop signature.rounds.Reading.step_loop (iter o v v1 v2 v3 i i1 arena scopes system meter
  next) fixed (o v v1 v2 v3 i i1 scopes system) over (iter arena meter next) at meter
  [signature.rounds.Reading.equation]
limit_fun signature.rounds.Reading.step (self arena scopes system keys meter) at meter
  [signature.rounds.Reading.step_loop]
limit_loop signature.rounds.Reading.settle_loop (self arena scopes system keys meter saved age
  width) fixed (scopes system keys) over (self arena meter saved age width) at meter
  [signature.rounds.Reading.step]
limit_fun signature.rounds.Reading.settle (self arena scopes system keys meter) at meter
  [signature.rounds.Reading.settle_loop]
limit_fun signature.rounds.Reading.component (self arena scopes system keys recursive meter) at meter
  [signature.rounds.Reading.step,signature.rounds.Reading.settle]
limit_loop signature.rounds.Reading.classify_loop (iter self arena scopes system meter v i) fixed
  (scopes system v i) over (iter self arena meter) at meter [budget.Meter.spend,
  signature.rounds.Reading.component]
limit_fun signature.rounds.Reading.classify (self arena scopes system domain meter) at meter
  [signature.rounds.Reading.classify_loop]
limit_loop signature.search.Domain.step_loop (frontier i v v1 arena scopes system state meter width)
  fixed (i v v1 scopes system width) over (frontier arena state meter) at meter [budget.Meter.spend,
  signature.rounds.Reading.classify]
limit_fun signature.search.Domain.step (self arena scopes system state meter frontier) at meter
  [signature.search.Domain.step_loop]
limit_loop signature.search.Domain.support_loop (frontier self arena scopes system state meter
  assigned verdict) fixed (self scopes system assigned) over (frontier arena state meter verdict) at
  meter [signature.search.Domain.step]
limit_fun signature.search.Domain.support (self arena scopes system state meter assigned) at meter
  [signature.search.Domain.support_loop]
limit_loop signature.search.Domain.enumerate_loop (frontier i v v1 arena scopes system state meter
  rule) fixed (i v v1 scopes system) over (frontier arena state meter rule) at meter
  [signature.search.Domain.step,signature.search.Domain.support]
limit_fun signature.search.Domain.enumerate (self arena scopes system state meter rule) at meter
  [signature.search.Domain.enumerate_loop]
limit_fun signature.search.Domain.solve (self arena scopes system state meter) at meter
  [signature.search.Domain.enumerate]
limit_fun signature.select.Domain.search (self arena scopes system state meter) at meter
  [signature.rounds.Reading.classify,signature.search.Domain.solve]
limit_fun signature.select.Selection.region (self arena scopes state groups parts meter) at meter
  [budget.Meter.stop,signature.select.Domain.search]
limit_fun signature.select.Selection.joint (self arena scopes state groups region meter) at meter
  [signature.select.Selection.region]
limit_fun signature.select.Selection.local (self arena scopes state keys meter) at meter
  [budget.Meter.stop,signature.rounds.Reading.component,signature.rounds.Reading.classify,
  signature.select.Domain.search]
/-- One loop returns the fields of its meter one by one. -/
private instance (priority := high) : Priced (signature.Selection × graph.Graph ×
    signature.rounds.Reading × Usize × Usize × Usize × Usize × Usize × Usize × Usize × Usize ×
    Option budget.Stop × Option Usize × signature.components.Partition ×
    signature.regions.Regions) := ⟨fun ⟨_,_,_,a,b,c,d,e,f,g,h,i,j,_,_⟩ => ⟨a,b,c,d,e,f,g,h,i,j⟩⟩

limit_loop signature.select.Selection.unit_loop0 (self arena scopes state meter groups regions i)
  fixed (scopes groups) over (self arena state meter regions i) at meter [budget.Meter.spend,
  signature.select.Selection.local]
limit_loop signature.select.Selection.unit_loop1 (iter self arena scopes state meter groups) fixed
  (scopes groups) over (iter self arena state meter) at meter [budget.Meter.spend,
  signature.select.Selection.joint]
limit_fun signature.select.Selection.unit (self arena scopes state keys meter) at meter
  [signature.select.Selection.unit_loop0,signature.select.Selection.unit_loop1]
limit_loop signature.equations.Selection.survey_loop (iter self arena scopes facts map meter) fixed
  (arena scopes facts map) over (iter self meter) at meter
  [signature.equations.Selection.references]
limit_fun signature.equations.Selection.survey (self arena scopes facts map keys meter) at meter
  [signature.equations.Selection.survey_loop]
limit_loop signature.select.Selection.select_loop1 (self arena scopes facts map meter known state
  order turn) fixed (scopes facts map known order) over (self arena meter state turn) at meter
  [signature.select.Selection.unit,signature.equations.Selection.survey]
limit_fun signature.select.Selection.select (self arena scopes facts map meter) at meter
  [budget.Meter.allocate,signature.select.Selection.select_loop1]
limit_fun signature.equations.System.analyze (self arena scopes facts meter) at meter
  [budget.Meter.allocate,budget.Meter.spend]
limit_fun signature.complete (arena scopes facts map result meter) at meter [signature.prepare_rewrite,
  signature.select.Selection.select,signature.equations.System.analyze]

end RustM4.Configured.SourceScheduledReadings
