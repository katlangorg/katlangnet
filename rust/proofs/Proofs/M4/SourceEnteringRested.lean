import Proofs.M4.SourceEnteringLoads
import Proofs.M4.SourceEnteringScopes
import Proofs.M4.SourceEnteringSeats

/-! The state before `resume` has two sources. The scopes come from the first analysis, and
nothing changes them on the way to `resume`. The graph comes from the second load. Here the facts
about the scopes are read in the accepted program and carried into the loaded graph, so `Rests`
speaks only about the first analysis and the open fact `Arrives` only about the second load. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion
open Ownership Structural
open SourceScheduledSettlement (Under Tall Rising)
open FixedMiss (Routed)

/-- The loaded graph keeps every record that the old scopes read. An old body keeps its clauses. -/
structure Extends (g h : graph.Graph) : Prop where
  nodes : ∀ (i : Nat) x, g.nodes.val[i]? = some x → h.nodes.val[i]? = some x
  members : ∀ (i : Nat) x, g.members.val[i]? = some x → h.members.val[i]? = some x
  patterns : ∀ (i : Nat) x, g.patterns.val[i]? = some x → h.patterns.val[i]? = some x
  bodies : ∀ (i : Nat) a, g.bodies.val[i]? = some a →
    ∃ b, h.bodies.val[i]? = some b ∧ b.arms = a.arms
  words : g.names.words.val.length ≤ h.names.words.val.length

/-- The scopes that the first analysis leaves, read in the accepted program. -/
structure Rested (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) (place : scope.Clause) :
    Prop where
  levels : s.levels.val.length ≤ g.bodies.val.length
  records : s.sites.val.length ≤ g.nodes.val.length
  indexed : s.indexed.val.length ≤ g.patterns.val.length
  blank : ∀ l ∈ s.levels.val, l.ingress = none → l.written.val = [] ∧ l.occurrences.val = []
  above : ∀ i j : graph.Instance, outgoing s.levels.val i = some j → hasParent s j
  routes : ∀ l ∈ s.levels.val, Routed g l.ingress
  sites : ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) →
    r.owner.val < g.bodies.val.length
  tables : Ownership.Tables s
  directory : Directory g s
  outer : hasParent s p.owner
  family : hasParent s place.family
  arm : ∃ a b, g.bodies.val[place.family.val]? = some a ∧ a.arms.val[place.index.val]? = some b
  directive : p.directive.val < g.members.val.length
  carried : Carried g s
  slight : Slight g s

/-- The graph that a clean second load leaves, without the facts of `Landed`. One more run of the
builder fits behind the old scopes, every read names a word, and each new body below the clause is
as the parser stored it. -/
structure Arrived (g : graph.Graph) (s : scope.Scopes) (body : graph.Instance) : Prop where
  names : ∃ cost, HeadBudget g cost ∧ BinderCredit s cost
  space : 1 + g.nodes.val.length + vacancy (feeAt g (bodyCost g)) (grown g s) ≤ Usize.max
  nodes : 2 * g.nodes.val.length ≤ Usize.max
  bodies : 2 * g.bodies.val.length ≤ Usize.max
  unused : s.unused.val.length + g.bodies.val.length ≤ Usize.max
  properties : s.properties.entries.val.length + vacancy (widthAt g) (grown g s) ≤ Usize.max
  reads : SourceScheduledSettlement.Reads g
  text : ∀ d, Layout g .Loaded d → ∀ (i : graph.Instance) a,
    i = body ∨ Descends d (.Body body) (.Body i) → ¬hasParent s i →
      g.bodies.val[i.val]? = some a → Unchanged g (hasParent s) a

variable {g h : graph.Graph} {p : prelude.Prelude} {s : scope.Scopes} {body : graph.Instance}
  {place : scope.Clause}

private theorem longer {α β : Type} {xs : List α} {ys : List β}
    (keep : ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y) : xs.length ≤ ys.length := by
  by_contra! high
  obtain ⟨_,read⟩ := keep _ _ (List.getElem?_eq_getElem high)
  exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp read).choose

private theorem Extends.size (more : Extends g h) :
    g.nodes.val.length ≤ h.nodes.val.length ∧ g.members.val.length ≤ h.members.val.length ∧
      g.patterns.val.length ≤ h.patterns.val.length ∧
        g.bodies.val.length ≤ h.bodies.val.length :=
  ⟨longer fun i x read => ⟨x,more.nodes i x read⟩,longer fun i x read => ⟨x,more.members i x read⟩,
    longer fun i x read => ⟨x,more.patterns i x read⟩,
    longer fun i x read => (more.bodies i x read).imp fun _ found => found.1⟩

/-- An expression that the settlement may follow stays one when the tables grow. -/
theorem tall_grow (nodes : ∀ (i : Nat) x, g.nodes.val[i]? = some x → h.nodes.val[i]? = some x)
    (words : g.names.words.val.length ≤ h.names.words.val.length)
    (bodies : g.bodies.val.length ≤ h.bodies.val.length) {k : Nat} {n : graph.Node}
    (t : Tall g k n) : Tall h k n := by
  induction t with
  | intro read _ _ member names block grace dot =>
    exact .intro (nodes _ _ read) grace dot
      (fun m k x o c same => (member m k x o c same).trans_le words)
      (fun k same => (names k same).trans_le words) (fun i same => (block i same).trans_le bodies)

private theorem Extends.tall (more : Extends g h) {k : Nat} {n : graph.Node} (t : Tall g k n) :
    Tall h k n := tall_grow more.nodes more.words more.size.2.2.2 t

private theorem Extends.rising (more : Extends g h) {n : graph.Node} (t : Rising g s n) :
    Rising h s n := by
  induction t with
  | top free => exact .top free
  | up read above held _ ih => exact .up read above (more.tall held) ih

private theorem Carried.grow (old : Carried g s) (more : Extends g h) : Carried h s where
  uses l mem n hit := more.tall (old.uses l mem n hit)
  idle := old.idle
  climb := old.climb
  sites n := more.rising (old.sites n)
  recorded := old.recorded
  found n r read := more.tall (old.found n r read)
  stored i n m hit := (old.stored i n m hit).trans_le more.size.2.1
  excluded := old.excluded

private theorem Extends.expansion (more : Extends g h) {ps qs : List graph.Pattern}
    (tree : Patterns.Expansion g ps qs) : Patterns.Expansion h ps qs := by
  induction tree with
  | empty => exact .empty
  | @node p ps children _ _ held _ _ one two =>
    refine .node ?_ one two
    unfold Patterns.Contents at held ⊢
    cases kid : Patterns.child p with
    | none => simpa [kid] using held
    | some id =>
      simp only [kid] at held ⊢
      obtain ⟨v,read,same⟩ := held
      exact ⟨v,more.patterns _ _ read,same⟩

private theorem Extends.directory (more : Extends g h) (old : Directory g s) : Directory h s := by
  intro id
  have here := old id
  split at here
  · rename_i yes
    obtain ⟨ps,⟨v,read,tree⟩,names⟩ := here
    rw [ite_eq_left yes]
    exact ⟨ps,⟨v,more.patterns _ _ read,more.expansion tree⟩,names⟩
  rename_i no
  rw [ite_eq_right no]
  exact here

private theorem Extends.route (more : Extends g h) {r : Option scope.Ingress} (old : Routed g r) :
    Routed h r := by
  unfold Routed at old ⊢
  split at old
  · obtain ⟨x,read,low⟩ := old
    exact ⟨x,more.members _ _ read,low.trans_le more.size.2.2.2⟩
  · exact old.trans_le more.size.2.2.2
  trivial

/-- The two sources together are ready for `resume`. The copy of the clause is the first body
behind the old ones, so no scope knows it. -/
theorem rested_ready (rest : Rested g p s place) (more : Extends g h) (land : Landed h body)
    (arrive : Arrived h s body) (new : g.bodies.val.length ≤ body.val)
    (stored : body.val < h.bodies.val.length) : Ready h p s body place where
  state := {
    links := land.access.edges
    readable := land.access.safe
    listed := land.stored.members
    names := arrive.names
    space := arrive.space
    nodes := arrive.nodes
    bodies := by
      have := land.size
      unfold Host.Storage.cells at this
      omega
    levels := rest.levels.trans more.size.2.2.2
    records := rest.records.trans more.size.1
    indexed := rest.indexed.trans more.size.2.2.1
    blank := rest.blank
    above := rest.above
    uses := fun l mem => by
      have := rest.slight.uses l mem
      have := more.size.1
      have := arrive.nodes
      omega
    children := fun l mem => by
      have := rest.slight.children l mem
      have := more.size.2.2.2
      have := arrive.bodies
      omega
    regions := by
      have := rest.slight.regions
      have := more.size.2.2.2
      have := arrive.bodies
      omega
    unused := arrive.unused
    properties := arrive.properties
    routes := fun l mem => more.route (rest.routes l mem)
    sites := fun n r read => (rest.sites n r read).trans_le more.size.2.2.2
    tables := rest.tables
    directory := more.directory rest.directory
    outer := rest.outer
    family := rest.family
    arm := by
      obtain ⟨a,b,read,arm⟩ := rest.arm
      obtain ⟨a',read',same⟩ := more.bodies _ _ read
      exact ⟨a',b,read',by rw [same]; exact arm⟩
    body := stored
    directive := rest.directive.trans_le more.size.2.1 }
  carried := rest.carried.grow more
  reads := arrive.reads
  new := by
    rintro ⟨_,read,_⟩
    have := (List.getElem?_eq_some_iff.mp read).choose
    have := rest.levels
    omega
  text := arrive.text

private theorem begun {a b : Analysis} {r} (run : materialization.begin a r = .ok b) :
    b.program = a.program ∧ b.scopes = a.scopes ∧ b.prelude = a.prelude := by
  rw [materialization.begin] at run
  iterate 4 obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl,rfl⟩

private theorem copied_scopes {b d : Analysis} {old item : modules.source.PendingBody}
    (made : materialization.copied b old = .ok (item,d)) :
    d.scopes = b.scopes ∧ d.prelude = b.prelude := by
  rw [materialization.copied] at made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨⟨_,_⟩,_,made⟩ := returned made
  iterate 3 obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  exact ⟨rfl,rfl⟩

private theorem loaded_scopes {d z : Analysis} {r : materialization.Request}
    {item : modules.source.PendingBody} {table : modules.source.Inputs}
    (call : materialization.load d r item table = .ok z) :
    z.scopes = d.scopes ∧ z.prelude = d.prelude := by
  unfold materialization.load at call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩

/-- A load that was not stopped keeps the graph of the second load. -/
private theorem loaded_graph {d z : Analysis} {r : materialization.Request}
    {item : modules.source.PendingBody} {table : modules.source.Inputs} {m : modules.source.Modules}
    {g : graph.Graph} {notes : reports.Reports}
    (run : modules.acquire.require d.program d.deferred.settings table d.modules item d.reports =
      .ok (m,g,notes))
    (call : materialization.load d r item table = .ok z) (fuel : z.meter.failure = none) :
    m.cancelled = false ∧ z.program = g := by
  rw [materialization.load,run,bind_ok] at call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨meter,stop,call⟩ := returned call
    cases Result.ok_injective call
    change meter.failure = none at fuel
    unfold budget.Meter.stop at stop
    dsimp only at stop
    split at stop
    · cases Result.ok_injective stop
      cases fuel
    rename_i old
    cases Result.ok_injective stop
    rw [fuel] at old
    exact (old rfl).elim
  rename_i live
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact ⟨by simpa using live,rfl⟩
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨by simpa using live,rfl⟩

/-- About the first analysis: what the scopes of an accepted program know. -/
def Rests : Prop := ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → ∀ a,
    with_modules t cap profile ops policy (some table) = .ok a →
    a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
    Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
      Rested a.program a.prelude a.scopes r.place

/-- Open, about the second load: a clean load keeps the old records, and the builder can run over
what it leaves. -/
def Arrives : Prop := ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → ∀ a,
    with_modules t cap profile ops policy (some table) = .ok a →
    a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
    Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
      ∀ b, materialization.begin a r = .ok b →
      ∀ item d, materialization.copied b r.item = .ok (item,d) →
      ∀ z, materialization.load d r item table = .ok z →
        z.reports.errors = 0#usize → z.provisional = false → z.meter.failure = none →
          Extends a.program z.program ∧ Arrived z.program a.scopes item.body

/-- The two sources give the state before `resume`. -/
theorem prepares_of (lands : Lands) (rests : Rests) (arrives : Arrives) : Prepares := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
    b start item d made z loaded clean full fuel
  obtain ⟨_,_,_,run,all⟩ := lands _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm
    body fresh b start item d made
  obtain ⟨_,form,deep⟩ := loaded_depth run (fun live => (all live).layout) loaded clean fuel
  obtain ⟨live,graph⟩ := loaded_graph run loaded fuel
  obtain ⟨more,arrive⟩ := arrives _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm body
    fresh b start item d made z loaded clean full fuel
  obtain ⟨program,scopes,prelude⟩ := begun start
  obtain ⟨scopes',prelude'⟩ := copied_scopes made
  obtain ⟨scopes'',prelude''⟩ := loaded_scopes loaded
  rw [scopes'',scopes',scopes,prelude'',prelude',prelude]
  refine rested_ready (rests _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm body fresh)
    more (graph ▸ all live) arrive ?_ (Under.stored (sourced form) deep)
  rw [(made_copy made).2.2.1,program]

end RustM4.Configured.SourceEntering
