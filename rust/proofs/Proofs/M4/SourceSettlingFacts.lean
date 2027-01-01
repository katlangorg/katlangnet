import Proofs.M4.SourceScheduledRewriting
import Proofs.M4.SourceScheduledChecksCalls
import Proofs.M4.SourceChoosingTour

/-! What a settled program gives to every later stage. The names and the
shapes here are fixed, later modules use them as they are. -/

namespace RustM4.Configured.SourceSettling

open Aeneas Aeneas.Std Result katlang_kernel SourceAdmission.SourceBranches

/-- An expression that the scope builder recorded in some body. -/
def Placed (s : scope.Scopes) (n : graph.Node) : Prop :=
  ∃ l ∈ s.levels.val, n ∈ l.occurrences.val

/-- What a settlement within its limits leaves for all the later stages. The first twelve fields
are fields of `SourceScheduledChecks.Standing`, with the loaded program, `s` and `f` in place of
the resolved state. The others are for the signature selection. -/
structure Firm (a : Analysis) (s : scope.Scopes) (f : «structure».Facts) : Prop where
  ground : SourceScheduledSettlement.Ground a.program s 302
  held : SourceScheduledSettlement.Held a.program f
  seats : ∀ l ∈ s.levels.val, SourceScheduledChecks.Seated a.program l
  upward : ∀ i : graph.Instance, i.val < a.program.bodies.val.length →
    ∃ k, SourceScheduledChecks.Upward s k (some i)
  uses : Ownership.total Ownership.occurrences s.levels.val ≤ a.program.nodes.val.length
  directive : f.prelude.directive.val < a.program.members.val.length
  misses : ∀ x ∈ f.summaries.val, SourceScheduledSettlement.Within a.program x.direct_miss
  levels : Access.Forest (Access.physical a.program s)
  root : ∀ i, a.root = some i → i ∈ s.order.val
  recovered : Ownership.Aligned f.recovered ∧
    ∀ m ∈ f.recovered.entries.val, m.val < a.program.members.val.length
  answers : f.offers.answers.entries.val.length + 304 ≤ Usize.max
  providers : SourceScheduledChecks.Supplied f
  parents : ∀ l ∈ s.levels.val, ∀ i, l.parent = some i → i.val < a.program.bodies.val.length
  owners : ∀ r, some r ∈ s.sites.val → r.owner.val < a.program.bodies.val.length
  rows : ∀ l ∈ s.levels.val, ∀ r ∈ l.written.val, Placed s r.value
  parts : ∀ (n : graph.Node) e es, Placed s n → a.program.nodes.val[n.val]? = some e →
    Ownership.children a.program e.term = some es → ∀ x ∈ es, Placed s x.1
  lists : ∀ v ∈ a.program.patterns.val, ∃ ys,
    Patterns.Expansion a.program v.val ys ∧ ys.length ≤ 134217728
  counts : a.program.patterns.val.length ≤ 33554432 ∧
    (a.program.patterns.val.map fun v => v.val.length).sum ≤ 134217728

/-- The parameter lists of a resolved program fit into one table. MODA proves this together with
the signature selection. -/
def Weighed : Prop := ∀ l, Schedule.Input l → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
  ∀ b, resolve a l.root = .ok b → b.meter.failure = none → ∃ w : Nat → Nat,
    (∀ i ∈ b.scopes.order.val, ∀ x, b.program.bodies.val[i.val]? = some x → ∃ v ys,
      b.program.patterns.val[x.parameters.val]? = some v ∧
      Patterns.Expansion b.program v.val ys ∧ ys.length ≤ w x.parameters.val) ∧
    b.scopes.captures.entries.val.length +
      ((List.range b.program.patterns.val.length).map w).sum ≤ Usize.max

/-- The reports count the bodies of each import. HOME proves this at the same time. -/
def Imported : Prop := ∀ l, Schedule.Input l → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
  ∀ b, resolve a l.root = .ok b → b.meter.failure = none →
    Ownership.Aligned b.reports.imports ∧
      b.reports.imports.entries.val.length + b.program.bodies.val.length ≤ Usize.max

end RustM4.Configured.SourceSettling
