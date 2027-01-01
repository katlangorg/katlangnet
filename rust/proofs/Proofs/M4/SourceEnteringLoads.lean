import Proofs.M4.SourceEnteringKey
import Proofs.M4.SourceEnteringVolume
import Proofs.M4.SourceEnteringWork
import Proofs.M4.SourceSelectedIndex
import Proofs.M4.SourceRequestLevels

/-! The second load from the graph that holds the copy. Everything that it reads of the
files comes from the first load: the cache, the import lists, the limits, and the room
that the first load left in each list. So only the graph is left to be described. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire

/-- The graph that holds the copy of a clause, as the second load needs it: valid stored
handles, room for every file that can still come, and a clause that is a finite tree. The
files can add `credit` records to the whole graph. -/
structure Poised (g : graph.Graph) (i : graph.Instance) (credit : Nat) : Prop where
  stored : Stored g
  access : GraphAccess g
  counted : Lowering.Counted g
  space : Lowering.Space g 3187750000
  links : g.links.val.length + 3187750000 ≤ Usize.max
  slots : SlotRoom g credit
  tree : ∃ k u, Compact g [.body i] k u ∧ u + 3187750000 ≤ Usize.max

/-- The copy of each clause that can be selected is ready for the second load, whatever the
first load has left for it. -/
def Copied : Prop := ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → ∀ a,
    with_modules t cap profile ops policy (some table) = .ok a →
    a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
    Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
      ∀ b, materialization.begin a r = .ok b →
      ∀ item d, materialization.copied b r.item = .ok (item,d) →
      ∀ l, acquire t a.document profile ops policy (some table) = .ok l →
      ∀ credit, Host.Storage.cells l.program + credit ≤ 3187900001 + 4 * ops.val.length →
        ∀ body, d.program.bodies.val[item.body.val]? = some body →
          Poised (opened d.program item body) item.body credit

/-- The scan of a tree does not read the names. -/
private theorem worded {g : graph.Graph} {xs : List Job} {k u : Nat} (tree : Compact g xs k u)
    (names : graph.Names) : Compact {g with names} xs k u := by
  induction tree with
  | empty => exact .empty
  | body read _ _ inside tail => exact .body read inside tail
  | row read _ _ inside tail => exact .row read inside tail
  | rest read order _ _ inside tail =>
    refine .rest read ?_ inside tail
    rw [← order]
    rename_i e _ _ _ _ _ _ _ _
    cases e.term
    case Dot _ _ _ args _ => cases args <;> rfl
    all_goals rfl

private theorem begun {a b : Analysis} {r} (run : materialization.begin a r = .ok b) :
    b.program = a.program ∧ b.modules = a.modules ∧ b.deferred = a.deferred := by
  rw [materialization.begin] at run
  iterate 4 obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl,rfl⟩

/-- The copy is a new body at the end, and the item keeps what it says about its owner. -/
theorem made_copy {b d : Analysis} {old item : modules.source.PendingBody}
    (made : materialization.copied b old = .ok (item,d)) :
    item.owner = old.owner ∧ d.deferred.settings = b.deferred.settings ∧
      item.body.val = b.program.bodies.val.length ∧
      b.program.bodies.val.length < d.program.bodies.val.length := by
  rw [materialization.copied] at made
  obtain ⟨_,slice,made⟩ := returned made
  cases Result.ok_injective slice
  obtain ⟨⟨_,_⟩,copy,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,place,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  obtain ⟨root,more⟩ := source_copy_root copy
  cases Result.ok_injective (root.symm.trans place)
  exact ⟨rfl,rfl,alloc.vec.Vec.len_val _,more⟩

private theorem few_names {table : modules.source.Inputs} {l : Loader} {g n settings} (built : Resources.Built g settings table l n) {m k : Nat}
    (room : g.names.words.val.length + (m + Resources.count table.resources.val) ≤ k) :
    n.words.val.length + m ≤ k := by
  have := built.words
  omega

/-- The second load returns, and its graph is complete. -/
def Lands : Prop := ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → ∀ a,
    with_modules t cap profile ops policy (some table) = .ok a →
    a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
    Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
      ∀ b, materialization.begin a r = .ok b →
      ∀ item d, materialization.copied b r.item = .ok (item,d) →
        ∃ m g notes, modules.acquire.require d.program d.deferred.settings table d.modules item d.reports =
            .ok (m,g,notes) ∧ (m.cancelled = false → Landed g item.body)

/-- The second load returns, if the graph with the copy is ready for it. -/
theorem request_lands (copy : Copied) : Lands := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
    b start item d made
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_documents
  obtain ⟨program,modules,deferred⟩ := begun start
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
    (worded tree n) (by omega)
  refine ⟨loads,_,scan,entering_plan (most := Usize.max) single.single ?_⟩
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
  have words := few_names built (m := spare 380 k) (k := Usize.max) (by
    rw [names,spelled]
    exact letters)
  have less : spare 380 k ≤ 3187750000 := by omega
  have asked : Imported.remaining k ≤ 256 := by
    have := bounded.1
    unfold Imported.remaining
    omega
  have space := poised.space.restrict less
  have slots := poised.slots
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

/-- The same with the finite layout alone. -/
theorem request_loads (copy : Copied) : Required := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
    b start item d made
  obtain ⟨m,g,notes,run,all⟩ := request_lands copy _ _ _ _ _ _ fit legal _ call root admitted pub
    ok i r arm body fresh b start item d made
  exact ⟨m,g,notes,run,fun live => (all live).layout⟩

end RustM4.Configured.SourceEntering
