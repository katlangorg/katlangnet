import Proofs.M4.SourceSettlingFalling
import Proofs.M4.SourceRecordingSolved
import Proofs.M4.SourceScheduleRefusals
import Proofs.M4.SourceSettlingStages

/-! The open facts about a resolved program, the two premises of the signature
selection, and all that a resolution within its limits has settled before. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open SourceAdmission.SourceBranches SourceSettling
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Elections)

/-- The program has a finite depth below every body of the scopes and below every expression that
the scopes record. -/
def Founded (s : scope.Scopes) (p : graph.Graph) : Prop :=
  ∃ q d, Structural.Layout p q d ∧ (∀ i ∈ s.order.val, preflight.Part.Body i ∈ d.nodes) ∧
    (∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, preflight.Part.Expr n ∈ d.nodes) ∧
    ∀ x ∈ d.nodes, ∃ m, Structural.Below d x m

/-- The parameter lists of the bodies stay short. MODA proves this together with
`Schedule.Choosing`. -/
def Shortened : Prop := ∀ l a s f k m g t h c n, Schedule.Chosen l a s f k m g t h c n →
  m.failure = none → ∀ ps : graph.Patterns, ((∃ x ∈ g.bodies.val, x.parameters = ps) ∨
    c.finished = true ∧ ∃ x ∈ c.plans.val, x.parameters = ps) →
      ∃ v ys, h.patterns.val[ps.val]? = some v ∧ Patterns.Expansion h v.val ys ∧ ys.length ≤ 402653184

/-- The refusals of a finished selection name stored equations, and few enough in every unit. MODA
proves this together with `Schedule.Choosing`. -/
def Declined : Prop := ∀ l a s f k m g t h c n, Schedule.Chosen l a s f k m g t h c n →
  c.finished = true → ∀ j, Schedule.Refusals c j

/-- All stages of a resolution that stayed within its limits. -/
structure Reached (l : Loaded) (a b : Analysis) (k : «structure».solve.Layers) (m : budget.Meter)
    (g : graph.Graph) (t : overlay.Map) (h : graph.Graph) (c : signature.Selection)
    (n : budget.Meter) (e o : reports.Reports) : Prop extends Solved l a b k m g t h c n e o where
  fine : m.failure = none
  firm : Firm a b.scopes b.facts
  found : SourceScheduledRewriting.Detected a b.scopes g t
  more : SourceScheduledRewriting.Extended g h
  done : SourceScheduledRewriting.Applied h t b.rewrites b.program b.map
  stable : Access.Placement.Stable a.program b.program
  nodes : a.program.nodes.val <+: b.program.nodes.val
  rows : a.program.rows.val <+: b.program.rows.val
  links : a.program.links.val <+: b.program.links.val
  patterns : a.program.patterns.val <+: b.program.patterns.val

variable {l : Loaded} {a b : Analysis}

/-- Every resolution within its limits has these stages. -/
theorem reached (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom) (few : FallbackRoom)
    (elect : Elections) (input : Schedule.Input l) {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (call : resolve a l.root = .ok b)
    (clean : b.meter.failure = none) :
    ∃ k m g t h c n e o, Reached l a b k m g t h c n e o := by
  obtain ⟨k,m,g,t,h,c,n,e,o,solved⟩ := solved input start call clean
  have state := solved.stages
  have fine := unspoiled state clean
  have found := SourceScheduledRewriting.detected_of narrow few state.toMapped fine
  have more := elect.extended _ _ _ _ _ _ _ _ _ _ _ state.toChosen fine
  have done := source_rewritten_state wide elect state fine
  have same := more.program
  have stable : Access.Placement.Stable g h := by
    rw [same]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have nodes : h.nodes = g.nodes := by rw [same]
  have rows : h.rows = g.rows := by rw [same]
  have links : h.links = g.links := by rw [same]
  exact ⟨k,m,g,t,h,c,n,e,o,{solved with
    fine, found, more, done
    firm := source_settled_facts narrow few state.toSettled fine
    stable := found.stable.trans (stable.trans done.stable)
    nodes := found.nodes.trans (nodes ▸ done.nodes)
    rows := found.rows.trans (rows ▸ done.rows)
    links := found.links.trans (links ▸ done.links)
    patterns := found.patterns.trans (done.patterns ▸ more.patterns)}⟩

end RustM4.Configured.SourceRecording
