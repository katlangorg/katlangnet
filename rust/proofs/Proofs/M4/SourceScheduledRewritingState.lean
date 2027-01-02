import Proofs.M4.SourceScheduledResolution
import Proofs.M4.SourceScheduleSpace
import Relations.M4.Patterns

/-! What detection, selection and rewriting leave behind. Detection and
rewriting only append to the loaded tables, and every handle that they store
stays inside its table. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas.Std katlang_kernel
open Host.Storage (cells)

/-- A target with other than 32 bit has 64. -/
theorem wide_max (small : Usize.max ≠ 4294967295) : 18446744073709551615 ≤ Usize.max := by
  have := System.Platform.numBits_eq
  simp only [Usize.max,Usize.numBits,UScalarTy.numBits] at small ⊢
  rcases this with eq | eq <;> simp [eq] at small ⊢

/-- What a detection leaves behind: the program `g` and the places `t`. The
loaded signatures need their own names and spans, and on 32 bit the loaded
rows have no smaller bound than half of the address space. -/
structure Detected (a : Analysis) (s : scope.Scopes) (g : graph.Graph) (t : overlay.Map) : Prop where
  stable : Access.Placement.Stable a.program g
  nodes : a.program.nodes.val <+: g.nodes.val
  rows : a.program.rows.val <+: g.rows.val
  links : a.program.links.val <+: g.links.val
  patterns : a.program.patterns.val <+: g.patterns.val
  flat : ∀ (i : Nat) v, a.program.patterns.val.length ≤ i → g.patterns.val[i]? = some v →
    ∀ p ∈ v.val, ∃ b, p.kind = .Bind b
  size : Usize.max ≠ 4294967295 → 2 * cells g + 4 ≤ Usize.max
  arena : (∀ ps ∈ a.program.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern a.program p) →
    (∀ id ∈ s.order.val, ∀ n o, scope.Scopes.binding s id n = .ok (some o) →
      o.capture.name.val < a.program.names.words.val.length) →
    2 * cells g + 4 ≤ Usize.max → Schedule.Arena g
  count : g.nodes.val.length ≤ 268435456
  places : t.places.val.length = g.nodes.val.length
  origins : ∀ (i : Nat) (p : overlay.Place), t.places.val[i]? = some p → ∀ n,
    p.origin = .Written n → (n.val = i ∧ i < a.program.nodes.val.length) ∨
      ∃ l ∈ s.levels.val, n ∈ l.occurrences.val
  targets : ∀ p ∈ t.places.val,
    p.detected.val < g.nodes.val.length ∧ p.rewritten.val < g.nodes.val.length
  routes : ∀ p ∈ t.places.val, ∀ m, p.route = .Declared m → m.val < g.members.val.length
  named : Ownership.Aligned t.named ∧
    ∀ n ∈ t.named.entries.val, SourceScheduledSettlement.Written a.program n

/-- A selection adds parameter lists to the detected program `g` and changes
nothing else, whether it ends, is refused or is skipped. -/
structure Extended (g h : graph.Graph) : Prop where
  program : h = {g with patterns := h.patterns}
  patterns : g.patterns.val <+: h.patterns.val
  few : h.patterns.val.length ≤ g.patterns.val.length + 576460752303423488
  finite : ∀ v ∈ h.patterns.val, ∃ ys, Patterns.Expansion h v.val ys ∧ ys.length ≤ 268435456
  arena : Schedule.Arena h

/-- What the rewrite reads of a selection `c`. -/
structure Elected (h : graph.Graph) (c : signature.Selection) : Prop where
  once : c.system.order.val.Nodup
  order : ∀ i ∈ c.system.order.val, i.val < h.bodies.val.length
  uses : c.system.uses.val.length = h.nodes.val.length
  signatures : c.system.signatures.val.length = h.bodies.val.length
  rows : c.system.rows.val.length = h.bodies.val.length
  nodes : ∀ v ∈ c.system.rows.val, ∀ n ∈ v.val, n.val < h.nodes.val.length
  total : (c.system.rows.val.map fun v => v.val.length).sum ≤ 536870912
  callees : ∀ x ∈ c.system.uses.val, ∀ i, x.callee = some i → i.val < h.bodies.val.length
  demands : ∀ x ∈ c.system.uses.val, ∀ d, x.demand = some d →
    d.reference.val < h.nodes.val.length ∧ d.callee.val < h.bodies.val.length ∧
      d.patterns.val < h.patterns.val.length
  equations : ∀ k, .Known (.Equation k) ∈ c.system.signatures.val →
    k.val < c.system.equations.val.length
  external : ∀ ps, .Known (.External ps) ∈ c.system.signatures.val →
    ps.val < h.patterns.val.length
  answers : ∀ x, some x ∈ c.answers.val → x.patterns.val < h.patterns.val.length
  plans : ∀ x ∈ c.plans.val, x.own.val < h.patterns.val.length ∧
    x.parameters.val < h.patterns.val.length
  forms : Ownership.Aligned c.forms
  bundles : RustM3.Names.Indexed c.bundles.keys ∧
    c.bundles.keys.keys.val.length = c.bundles.values.val.length

/-- MODA proves this together with `Schedule.Choosing`. -/
structure Elections : Prop where
  extended : ∀ l a s f k m g t h c n, Schedule.Chosen l a s f k m g t h c n →
    m.failure = none → Extended g h
  elected : ∀ l a s f k m g t h c n, Schedule.Chosen l a s f k m g t h c n →
    c.finished = true → signature.Selection.refused c 0#usize = .ok false → Elected h c
  ordered : ∀ l a s f k m g t h c n, Schedule.Chosen l a s f k m g t h c n →
    c.finished = true → signature.Selection.refused c 0#usize = .ok false →
      ∀ i ∈ c.system.order.val, i ∈ s.order.val

/-- What a rewrite leaves behind, complete or stopped. -/
structure Applied (h : graph.Graph) (t : overlay.Map) (r : rewrite.Rewrites)
    (p : graph.Graph) (u : overlay.Map) : Prop where
  stable : Access.Placement.Stable h p
  nodes : h.nodes.val <+: p.nodes.val
  rows : h.rows.val <+: p.rows.val
  links : h.links.val <+: p.links.val
  patterns : p.patterns = h.patterns
  arena : Schedule.Arena p
  places : u.places.val.length = p.nodes.val.length
  kept : ∀ (i : Nat) (x : overlay.Place), t.places.val[i]? = some x →
    ∃ y : overlay.Place, u.places.val[i]? = some y ∧ y.origin = x.origin ∧ y.detected = x.detected
  origins : ∀ y ∈ u.places.val, ∀ n, y.origin = .Written n →
    ∃ x ∈ t.places.val, x.origin = .Written n
  targets : ∀ y ∈ u.places.val,
    y.detected.val < p.nodes.val.length ∧ y.rewritten.val < p.nodes.val.length
  routes : ∀ y ∈ u.places.val, ∀ m, y.route = .Declared m → m.val < p.members.val.length
  named : u.named = t.named
  lifted : Ownership.Aligned r.lifted
  applications : ∀ x ∈ r.applications.val, x.owner.val < p.bodies.val.length ∧
    x.demand.reference.val < p.nodes.val.length ∧ x.demand.patterns.val < p.patterns.val.length ∧
    x.call.val < p.nodes.val.length ∧ x.arguments.val < p.rows.val.length
  issues : ∀ x ∈ r.issues.val, x.owner.val < p.bodies.val.length ∧ match x.problem with
    | .Unsupplied d _ => d.reference.val < p.nodes.val.length
    | .Family n i _ _ => n.val < p.nodes.val.length ∧ i.val < p.bodies.val.length

/-- The detected expression below a node is stored and finite. A walk through it meets at most `k`
places. A loaded expression in it is a recorded one. -/
inductive Grown (a : graph.Graph) (s : scope.Scopes) (g : graph.Graph) : Nat → graph.Node → Prop
  | intro {n : graph.Node} {e : graph.Expression} {es : List Ownership.Address}
      {w : Ownership.Address → Nat} {k : Nat} (read : g.nodes.val[n.val]? = some e)
      (parts : Ownership.children g e.term = some es)
      (old : n.val < a.nodes.val.length → ∃ l ∈ s.levels.val, n ∈ l.occurrences.val)
      (names : ∀ i, e.term = .Read i ∨ e.term = .Parameter i → i.val < g.names.words.val.length)
      (member : ∀ m i x o c, e.term = .Dot m i x o c → i.val < g.names.words.val.length)
      (block : ∀ i, e.term = .Block i → i.val < g.bodies.val.length)
      (below : ∀ x ∈ es, Grown a s g (w x) x.1) (size : 1 + (es.map w).sum ≤ k) : Grown a s g k n

def DetectedTrees : Prop := ∀ l a s f k m g t, Schedule.Mapped l a s f k m g t → m.failure = none →
  ∃ W : graph.Instance → Nat,
    (∀ xs : List graph.Instance, xs.Nodup → (xs.map W).sum ≤ 134217728) ∧
    ∀ i v, s.levels.val[i.val]? = some v → ∃ w : scope.Row → Nat,
      (∀ r ∈ v.written.val, ∃ p, t.places.val[r.value.val]? = some p ∧
        Grown a.program s g (w r) p.detected) ∧ (v.written.val.map w).sum ≤ W i

end RustM4.Configured.SourceScheduledRewriting
