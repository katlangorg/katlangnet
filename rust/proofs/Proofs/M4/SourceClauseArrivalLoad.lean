import Proofs.M4.SourceClauseArrivalWalk

/-! Start the strengthened plan from the files and resource index that
`require` restores. The ordinary landing theorem supplies the layout of
the very same return. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses
open SourceEntering SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire

private theorem traced_return (copy : Copied) {t cap profile ops policy table}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table)) {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (root : a.document.root ≠ none) (admitted : a.admission = some .Admitted)
    (pub : a.modules.published = true) (ok : Admissible a)
    {i r} (arm : EnteredArm a i r) (body : r.item.body = i) (fresh : r.item.refused = none)
    {b d : Analysis} (start : materialization.begin a r = .ok b)
    {item} (made : materialization.copied b r.item = .ok (item,d))
    {source} (first : First source a.program d.program item) :
    ∃ m h out, modules.acquire.require d.program d.deferred.settings table d.modules item d.reports =
      .ok (m,h,out) ∧ ∃ cost, Trail source a.program h cost ∧ SourceScheduledSettlement.Reads h := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_documents
  obtain ⟨program,modules,deferred⟩ :=
    (prior% SourceEnteringLoads Configured.SourceEntering.begun) start
  obtain ⟨names,state,_⟩ := source_copy_names made
  obtain ⟨owner,settings,place,more⟩ := made_copy made
  rw [program] at names place more
  rw [modules] at state
  rw [deferred] at settings
  have low : item.body.val < d.program.bodies.val.length := by rw [place]; exact more
  have read := List.getElem?_eq_getElem low
  have word := published_word fit legal call admitted
  -- the files that the first load left
  obtain ⟨l,_,acquired,_,listed,_⟩ := request_source call admitted arm
  obtain ⟨_,_,_,_,_,_,_,load,pass,ready,pub',root',_,_,_,check⟩ :=
    Access.source_entry call admitted
  cases Result.ok_injective (load.symm.trans acquired)
  obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub' ready root'
  have clean : a.document.diagnostics.errors.val = 0 := by rw [same]; exact ready.1
  have stock := first_stock fit legal (Route.entry call legal).1 clean acquired
  have volume := first_volume fit legal (Route.entry call legal).1 clean acquired
  have kept := (Route.retains pass).2.2.1
  have placed := Access.Placement.checked pass ready
  have files : a.modules = {l.modules with published := true} := by rw [same,← kept]
  have size : a.program.bodies.val.length = l.program.bodies.val.length := by
    rw [(Access.admission_gate check).2.1]
    have := congrArg List.length placed.fields
    rwa [List.length_map,List.length_map] at this
  have spelled : a.program.names = l.program.names := by
    rw [(Access.admission_gate check).2.1,placed.names]
  refine single.single.selected_required live fit call admitted program modules made read ?_
  intro l₀ n k new built _ shape index
  have past : k.state = {d.modules with
      missing := false, cancelled := false, published := false} :=
    (congrArg Loader.state shape :)
  have limits : k.limits = l₀.limits := (congrArg Loader.limits shape :)
  have bounded : Limited table k := by
    unfold Limited
    rw [limits]
    exact ⟨built.amount,built.size⟩
  rw [state,files] at past
  have requests : k.state.requests = l.modules.requests := (congrArg (·.requests) past :)
  have poised := copy _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm body fresh b start
    item d made _ acquired _ (volume k bounded (congrArg (·.aggregate) past) requests) _ read
  let g := opened d.program item d.program.bodies.val[item.body.val]
  have wide := Unloaded.extended (g := g) built.names poised.access.edges
  have safe := Unloaded.readable poised.access.safe n
  have long : (opened {d.program with names := n} item
      d.program.bodies.val[item.body.val]).bodies.val.length = d.program.bodies.val.length :=
    Lowering.put_length _ _ _
  obtain ⟨steps,cost,tree,small⟩ := poised.tree
  obtain ⟨loads,scan,count⟩ := Discovery.bounded wide safe k.directive (selected_sites item)
    ((prior% SourceEnteringLoads Configured.SourceEntering.worded) tree n) (by omega)
  have key : k.directive = a.deferred.settings.directive := by
    have := (congrArg Loader.directive shape :)
    rw [this,← settings]
    exact (loader_fields new).1
  have sources : k.state.sources = l.modules.sources := (congrArg (·.sources) past :)
  have splices : k.state.splices = l.modules.splices := (congrArg (·.splices) past :)
  have waiting : k.state.deferred = l.modules.deferred := (congrArg (·.deferred) past :)
  have same_file : ∀ u s, SourceImage.Recorded k.state u s ↔
      SourceImage.Recorded l.modules u s := fun _ _ => by
    simp only [SourceImage.Recorded,sources]
  have known : ∀ u, Known l.modules u → Known k.state u := fun u hit =>
    hit.later fun _ present => present.imp fun s => (same_file _ s).mpr
  obtain ⟨room,letters⟩ := stock.room k bounded (congrArg (·.aggregate) past) requests
  have visits : (Loading.visits (selected_context item) loads.val).length = loads.val.length :=
    List.length_map _
  have words := (prior% SourceEnteringLoads Configured.SourceEntering.few_names) built (m := spare 380 k) (k := Usize.max) (by
    rw [names,spelled]
    exact letters)
  have less : spare 380 k ≤ 3187750000 := by omega
  have asked : Imported.remaining k ≤ 256 := by
    have := bounded.1
    unfold Imported.remaining
    omega
  have space := poised.space.restrict less
  have slots := poised.slots
  have trail : Trail source a.program (opened {d.program with names := n} item
      d.program.bodies.val[item.body.val]) (futureSlots k) :=
    .start first built.names read (by unfold futureSlots; omega)
  have reads : SourceScheduledSettlement.Reads (opened {d.program with names := n} item
      d.program.bodies.val[item.body.val]) := by
    intro e mem q get
    exact (first.reads e mem q get).trans_le (
      (prior% SourceScheduledTablesWords Configured.SourceScheduledTables.embedded) built.names)
  have free : FreeRoots k.state (opened {d.program with names := n} item
      d.program.bodies.val[item.body.val]) := by
    refine FreeRoots.keep ?_ (first.opened_keep built.names)
    intro u s j entry root
    have clear := (first_roots fit legal (Route.entry call legal).1 clean acquired).stable placed
    obtain ⟨x,hit,no⟩ := clear u s j ((same_file _ _).mp entry) root
    rw [(Access.admission_frame check).2.2.1]
    exact ⟨x,hit,no⟩
  refine ⟨loads,_,scan,plan (most := Usize.max) (body := item.body) single.single ?_ trail ?_ free reads⟩
  rotate_left
  ·
    intro y mem
    obtain ⟨z,at_,rfl⟩ := List.mem_map.mp mem
    exact first.outside built.names read ⟨wide,safe⟩ scan z at_
  refine ⟨index.targets,index.registry,index.slots _ _,
    stock.shelf.move sources splices (by rw [requests]),index.cycles.imports,?_,
    ⟨?_,?_,?_,?_⟩,⟨⟨⟨index.targets.names,poised.counted,⟨words,space.nodes,space.rows,
      space.patterns,space.members,space.bodies,space.identities⟩⟩,?_⟩,?_⟩,
    ⟨poised.stored.empty,poised.stored.nested,poised.stored.members⟩,⟨wide,safe⟩,
    ⟨slots.cells,slots.arms,slots.links⟩,?_,?_,?_,?_,?_,bounded⟩
  · intro u s j entry root
    have := stock.roots u s j ((same_file u s).mp entry) root
    rw [long]
    omega
  · rw [bounded.1]
    exact Nat.min_le_right _ _
  · rw [bounded.2]
    exact Nat.min_le_right _ _
  · rw [requests]
    exact stock.requests
  · rw [waiting,splices,visits]
    omega
  · exact (Nat.add_le_add_left less _).trans poised.links
  · rw [visits]
    omega
  · rw [key]
    exact built.names _ _ (by rw [names]; exact word)
  · intro y mem
    obtain ⟨z,at_,rfl⟩ := List.mem_map.mp mem
    refine ⟨known _ ?_,scanned_reads wide safe ?_ scan z at_⟩
    · change Known l.modules item.owner
      rw [owner]
      exact stock.owners _ listed
    rw [key]
    exact built.names _ _ (by rw [names]; exact word)
  · rw [long]
    exact low
  · intro q mem
    rw [waiting] at mem
    exact known _ (stock.owners q mem)
  · unfold due
    rw [waiting,splices,visits]
    omega

/-- Production evidence for the arrived graph and the old scopes. -/
structure Outcome (source : graph.Graph) (a : Analysis) (place : scope.Clause) (g : graph.Graph) (body : graph.Instance) :
    Prop where
  old : Rested a.program a.prelude a.scopes place
  landed : Landed g body
  trail : ∃ cost, Trail source a.program g cost
  reads : SourceScheduledSettlement.Reads g
  fresh : body.val = a.program.bodies.val.length

theorem outcome (room : Roomy) (facts : SourceScheduledChecks.Standings) (slim : Slim)
    {t cap profile ops policy table}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table)) {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (root : a.document.root ≠ none) (admitted : a.admission = some .Admitted)
    (pub : a.modules.published = true) (ok : Admissible a)
    {i r} (arm : EnteredArm a i r) (body : r.item.body = i) (fresh : r.item.refused = none)
    {b d z : Analysis} (start : materialization.begin a r = .ok b)
    {item} (made : materialization.copied b r.item = .ok (item,d))
    (loaded : materialization.load d r item table = .ok z) (fuel : z.meter.failure = none) :
    ∀ l, acquire t a.document profile ops policy (some table) = .ok l →
      Outcome l.program a r.place z.program item.body := by
  intro l acquired
  have copy := copied_of room (sound_of facts slim) waiting_trees
  have first := first_copy room facts slim fit legal call admitted arm body start made l acquired
  obtain ⟨m,h,out,run,cost,trail,reads⟩ :=
    traced_return copy fit legal call root admitted pub ok arm body fresh start made first
  obtain ⟨_,_,_,same,land⟩ := request_lands copy _ _ _ _ _ _ fit legal _ call root admitted pub
    ok i r arm body fresh b start item d made
  cases Result.ok_injective (run.symm.trans same)
  obtain ⟨live,graph⟩ :=
    (prior% SourceEnteringRested Configured.SourceEntering.loaded_graph) run loaded fuel
  rw [graph]
  exact ⟨rests_of (tallies_of facts) _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm
    body fresh,land live,⟨cost,trail⟩,reads,first.body⟩

end RustM4.Configured.SourceClauseArrival
