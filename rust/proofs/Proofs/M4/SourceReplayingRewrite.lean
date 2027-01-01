import Proofs.M4.SourceReplayingStages
import Proofs.M4.SourceScheduleHandles

/-! What the planned rewrite reads of a selection, and what it leaves behind. The statements hold on
32 and on 64 bits. The size check of the approved changes counts the rows too, and the rewrite pays
for each new expression and row. So a finished rewrite stays far below the address space, and a
stopped one has at most one unpaid occurrence. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas.Std katlang_kernel
open Host.Storage (cells)
open SourceScheduledRewriting (Elected)
open SourceChoosing (Stored)
open SourceSettling (Placed)

/-- An admitted program has few rows. The planned size check refuses every other one. -/
def RowRoom : Prop := ∀ l a s f k m, Schedule.Settled l a s f k m → m.failure = none →
  a.program.rows.val.length ≤ 134217728

/-- A selection keeps every stored address in place, also on 32 bits. -/
theorem Widened.handles {g h : graph.Graph} (x : Widened g h) (base : Schedule.Handles g) :
    Schedule.Handles h := by
  obtain ⟨ps,rfl⟩ : ∃ ps, h = {g with patterns := ps} := ⟨_,x.program⟩
  have grow := x.patterns.length_le
  have large := RustM3.Driver.platform
  refine ⟨?_,base.chains,?_,fun e mem => ?_,base.rows,base.operands,x.stored⟩
  · intro v mem
    obtain ⟨ys,full,short⟩ := x.finite v mem
    have := SourceScheduledRewriting.expansion_long full
    omega
  · intro y mem
    obtain ⟨one,two,three,four,five,six⟩ := base.bodies y mem
    exact ⟨one,two,lt_of_lt_of_le three grow,four,five,fun z hit =>
      ⟨(six z hit).1,lt_of_lt_of_le (six z hit).2 grow⟩⟩
  · have entry := base.terms e mem
    generalize e.term = u at entry ⊢
    cases entry with
    | hole => exact .hole
    | grace ok => exact .grace ok
    | ordinary ok => exact .ordinary ok

/-- The lists that a rewrite can read have short walks. Other lists of the program can be longer. -/
structure Concise (h : graph.Graph) (c : signature.Selection) : Prop where
  external : ∀ ps, .Known (.External ps) ∈ c.system.signatures.val → Brief h 402653184 ps
  answers : ∀ x, some x ∈ c.answers.val → Brief h 402653184 x.patterns
  plans : ∀ x ∈ c.plans.val, Brief h 402653184 x.parameters
  demands : ∀ x ∈ c.system.uses.val, ∀ d, x.demand = some d → Brief h 402653184 d.patterns

/-- What a rewrite leaves behind, complete or stopped. The fields are those of `Applied`. Only the
bound on the whole program is missing, because a stopped rewrite can fail it on 32 bits. -/
structure Renewed (h : graph.Graph) (t : overlay.Map) (r : rewrite.Rewrites) (p : graph.Graph)
    (u : overlay.Map) : Prop where
  stable : Access.Placement.Stable h p
  nodes : h.nodes.val <+: p.nodes.val
  rows : h.rows.val <+: p.rows.val
  links : h.links.val <+: p.links.val
  patterns : p.patterns = h.patterns
  handles : Schedule.Handles p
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

/-- The limits within which the rewrite of a planned selection runs. MODA proves them. -/
structure Sufficing : Prop where
  concise : ∀ l a s f k m g t h c n, Decided l a s f k m g t h c n → c.finished = true → Concise h c
  limit : ∀ l a s f k m g t h c n, Decided l a s f k m g t h c n → m.failure = none →
    n.max_storage.val ≤ 16777216
  few : ∀ l a s f k m g t h c n, Decided l a s f k m g t h c n → n.failure = none →
    h.patterns.val.length ≤ 134217728
  skipped : ∀ l a s f k m g t h c n, Decided l a s f k m g t h c n → m.failure ≠ none →
    h = g ∧ n = m ∧ c.finished = false
  visited : ∀ l a s f k m g t h c n, Decided l a s f k m g t h c n → c.finished = true →
    ∀ v ∈ c.system.rows.val, Stored h t (Placed s) v

/-- What the recovery of an interrupted selection leaves for its rewrite. MODA proves it. -/
def Reviving : Prop := ∀ l a s f k m g t h c n, Decided l a s f k m g t h c n → c.interrupted ≠ none →
  ∀ b, budget.Meter.apart n = .ok b → ∀ p d z,
    planned.signature.prepare_rewrite h s f t c b = .ok (p,d,z) → z.failure = none →
      m.failure = none ∧ Widened g p ∧ Elected p d ∧ Concise p d ∧ z.max_storage.val ≤ 16777216 ∧
        (∀ i ∈ d.system.order.val, i ∈ s.order.val) ∧ ∀ v ∈ d.system.rows.val, Stored p t (Placed s) v

/-- The program `p` and the places `u` that the reports read after a planned rewrite. `h` and `t`
are the program and the places before it. The fields are those of `Printed`, again without the bound
on the whole program. -/
structure Reprinted (a : Analysis) (h : graph.Graph) (t : overlay.Map) (r : rewrite.Rewrites)
    (p : graph.Graph) (u : overlay.Map) : Prop where
  stable : Access.Placement.Stable a.program p
  loaded : a.program.nodes.val <+: h.nodes.val ∧ a.program.rows.val <+: h.rows.val ∧
    a.program.links.val <+: h.links.val ∧ a.program.patterns.val <+: h.patterns.val
  nodes : h.nodes.val <+: p.nodes.val
  rows : h.rows.val <+: p.rows.val
  links : h.links.val <+: p.links.val
  patterns : h.patterns.val <+: p.patterns.val
  handles : Schedule.Handles p
  before : t.places.val.length = h.nodes.val.length
  places : u.places.val.length = p.nodes.val.length
  kept : ∀ (i : Nat) (x : overlay.Place), t.places.val[i]? = some x →
    ∃ y : overlay.Place, u.places.val[i]? = some y ∧ y.origin = x.origin ∧ y.detected = x.detected
  origins : ∀ y ∈ u.places.val, ∀ n, y.origin = .Written n → n.val < a.program.nodes.val.length
  targets : ∀ y ∈ u.places.val,
    y.detected.val < p.nodes.val.length ∧ y.rewritten.val < p.nodes.val.length
  routes : ∀ y ∈ u.places.val, ∀ m, y.route = .Declared m → m.val < p.members.val.length
  issues : ∀ x ∈ r.issues.val, x.owner.val < p.bodies.val.length ∧ match x.problem with
    | .Unsupplied d _ => d.reference.val < p.nodes.val.length
    | .Family n i _ _ => n.val < p.nodes.val.length ∧ i.val < p.bodies.val.length
  faults : ∀ x ∈ r.issues.val, ∀ (n : graph.Node) y i,
    reports.formation.fault_node x.problem = .ok n → u.places.val[n.val]? = some y →
      y.origin = .Written i → SourceScheduledSettlement.Written a.program i

end RustM4.Configured.SourceReplaying
