import Proofs.M4.SourceSettlingFalling
import Proofs.M4.SourceSettlingStages

/-! What validation and classification read of a finished resolution. The
scopes and the structural facts are those of the settlement. The program and
its map come from the detection, the selection and the rewrite. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Elections detected_of)

/-- The open rows of a resolved program stay shallow, and their written expressions stay in
their tables. -/
def Targets : Prop := ∀ l, Schedule.Input l → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
  ∀ b, resolve a l.root = .ok b → b.meter.failure = none →
    ∀ i ∈ b.scopes.order.val, ∀ x v, b.program.bodies.val[i.val]? = some x →
      b.program.rows.val[x.opens.val]? = some v → ∀ n ∈ v.val,
        SourceScheduledChecks.Deep b.program 1024 n ∧
        ∀ m q raw, SourceScheduledChecks.Heads b.program n m → b.map.places.val[m.val]? = some q →
          q.origin = .Written raw → SourceScheduledSettlement.Written a.program raw

/-- With the open rows known, a resolution within its limits leaves everything that the later
stages read. -/
theorem standings_of_targets (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom)
    (few : FallbackRoom) (elect : Elections) (weigh : Weighed) (count : Imported)
    (aims : Targets) : SourceScheduledChecks.Standings := by
  intro l input a old start b run clean
  obtain ⟨root,k,m,g,t,h,c,n,r,state⟩ := resolved input start run clean
  have fine := unspoiled state clean
  have firm := source_settled_facts narrow few state.toSettled fine
  have found := detected_of narrow few state.toMapped fine
  have more := elect.extended _ _ _ _ _ _ _ _ _ _ _ state.toChosen fine
  have done := source_rewritten_state wide elect state fine
  have same := more.program
  have stable : Access.Placement.Stable g h := by
    rw [same]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have nodes : h.nodes = g.nodes := by rw [same]
  have rows : h.rows = g.rows := by rw [same]
  have links : h.links = g.links := by rw [same]
  have falls := rewritten_falls wide elect state fine
  exact {
    ground := firm.ground
    held := firm.held
    stable := found.stable.trans (stable.trans done.stable)
    nodes := found.nodes.trans (nodes ▸ done.nodes)
    rows := found.rows.trans (rows ▸ done.rows)
    links := found.links.trans (links ▸ done.links)
    patterns := found.patterns.trans (done.patterns ▸ more.patterns)
    arena := done.arena
    places := done.places
    origins := fun p hit n eq => by
      obtain ⟨x,mem,written⟩ := done.origins p hit n eq
      obtain ⟨i,low,read⟩ := List.mem_iff_getElem.mp mem
      rcases found.origins i x (List.getElem?_eq_some_iff.mpr ⟨low,read⟩) n written with own |
          placed
      · exact own.1 ▸ own.2
      · obtain ⟨v,level,mem⟩ := placed
        obtain ⟨read,_⟩ := firm.ground.occurrences v level n mem
        exact (List.getElem?_eq_some_iff.mp read).choose
    routes := done.routes
    lists := weigh l input a old start b run clean
    seats := firm.seats
    upward := firm.upward
    uses := firm.uses
    directive := firm.directive
    misses := firm.misses
    finite := fun i y x v _ _ body row n mem => falls_finite falls done.arena.terms
      (done.arena.rows v (List.mem_of_getElem? row) n mem)
    imports := count l input a old start b run clean
    levels := firm.levels
    root := fun i eq => firm.root i (root ▸ eq)
    recovered := firm.recovered
    answers := firm.answers
    targets := aims l input a old start b run clean
    providers := firm.providers }

end RustM4.Configured.SourceSettling
