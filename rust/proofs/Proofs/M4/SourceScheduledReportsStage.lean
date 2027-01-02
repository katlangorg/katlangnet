import Proofs.M4.DetectionPlacement
import Proofs.M4.SourceScheduleHandles
import Proofs.M4.SourceScheduledReportsRetain
import Proofs.M4.SourceScheduledReportsLoader
import Proofs.M4.SourceScheduledReportsSelecting
import Proofs.M4.SourceScheduledReportsTraced
import Proofs.M4.SignaturePlacement
import Proofs.M4.SourceScheduledResolution
import Proofs.M4.SourceChoosingOrders

/-! What the reports read after a settlement within its limits, and the
reports of the selection. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via Ground Held entry_ground opened)
open SourceScheduledChecks SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom settled_state)

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- The program `p` and the places `u` that the reports read. `h` and `t` are the program and the
places before the rewrite. The rewrite is complete, stopped or never begun. -/
structure Printed (a : Analysis) (h : graph.Graph) (t : overlay.Map) (r : rewrite.Rewrites)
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
  -- Added: `fixed_declaration` follows the receivers of this expression.
  faults : ∀ x ∈ r.issues.val, ∀ (n : graph.Node) y i, reports.formation.fault_node x.problem = .ok n →
    u.places.val[n.val]? = some y → y.origin = .Written i → SourceScheduledSettlement.Written a.program i

/-- After every settlement that stayed within its limits. -/
def Printing : Prop := ∀ l a s f k m g t h c n r p u z,
  Schedule.Rewrote l a s f k m g t h c n r p u z → m.failure = none → Printed a h t r p u

/-- What the reports read of a selection that finished or stopped at a waiting clause. -/
structure Choice (h : graph.Graph) (c : signature.Selection) : Prop where
  once : c.system.order.val.Nodup
  order : ∀ i ∈ c.system.order.val, i.val < h.bodies.val.length
  uses : c.system.uses.val.length = h.nodes.val.length
  signatures : c.system.signatures.val.length = h.bodies.val.length
  rows : c.system.rows.val.length = h.bodies.val.length
  known : ∀ k, .Known (.Equation k) ∈ c.system.signatures.val →
    k.val < c.system.equations.val.length
  owners : ∀ e ∈ c.system.equations.val, e.owner.val < h.bodies.val.length
  callees : ∀ x ∈ c.system.uses.val, ∀ i, x.callee = some i → i.val < h.bodies.val.length
  markers : ∀ x ∈ c.system.uses.val, ∀ i, x.marker = some i → i.val < h.members.val.length
  refusals : ∀ x ∈ c.refusals.val, ∀ k ∈ x.equations.val, k.val < c.system.equations.val.length
  plans : ∀ x ∈ c.plans.val, ∀ d ∈ x.dependencies.val,
    d.reference.val < h.nodes.val.length ∧ d.patterns.val < h.patterns.val.length

/-- The completion walk of the program before the rewrite. `World` and `Furnished` are published
in `Proofs/M4/SourceChoosing*.lean`. -/
def Walkable (h : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map) : Prop :=
  ∃ R D T, SourceChoosing.World h s f t R ∧ SourceChoosing.Furnished h s t R D T ∧ T + 1 < Usize.max

/-- The selection reads nothing unless settlement stayed within its limits. An interrupted
selection is not finished. -/
def Choices : Prop := ∀ l a s f k m g t h c n, Schedule.Chosen l a s f k m g t h c n →
  c.finished = true ∨ c.interrupted ≠ none →
    m.failure = none ∧ (c.interrupted ≠ none → c.finished = false) ∧ Choice h c ∧ Walkable h s f t

/-- The recovery of an interrupted selection, up to its last reports. -/
def Resumed : Prop := ∀ l a s f k m g t h c n, Schedule.Chosen l a s f k m g t h c n →
  c.interrupted ≠ none → ∀ b, budget.Meter.apart n = .ok b → ∀ p d z,
    signature.prepare_rewrite h s f t c b = .ok (p,d,z) → z.failure = none →
      Choice p d ∧ Walkable p s f t ∧ ∀ e, rewrite.Rewrites.empty = .ok e →
        ∃ q u y r, rewrite.prepared p t s f d z e = .ok (q,u,y,r) ∧ Printed a p t r q u

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n z : budget.Meter} {g h p : graph.Graph} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites} {e o : reports.Reports}

/-- The bodies of the loaded program are few. -/
theorem few_bodies (state : Schedule.Settled l a s f k m) :
    4 * a.program.bodies.val.length < Usize.max := by
  obtain ⟨input,⟨old,start⟩,_⟩ := state
  obtain ⟨same,_,_⟩ := opened start
  obtain ⟨_,_,nodes,_⟩ :=
    Schedule.initial_counts Expansion.ParserJobs.source_parser_actions input
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  unfold HostRules.nodeUnits at nodes
  rw [same]
  omega

theorem units_stable (same : Access.Placement.Stable g h) : units h = units g := by
  have eq := congrArg (List.filterMap fun x : graph.Algorithm => x.module.map (·.val)) same.fields
  rw [List.filterMap_map,List.filterMap_map] at eq
  exact eq

/-- What the settlement and the placement of the bodies give the reports. -/
theorem paged (state : Schedule.Settled l a s f k m) (ground : Ground a.program s 302)
    (same : Access.Placement.Stable a.program p)
    (nodes : a.program.nodes.val.length ≤ p.nodes.val.length) : Page a.program p s := by
  have homed := (settled_read state).homes
  obtain ⟨_,⟨_,start⟩,_⟩ := id state
  rw [← (opened start).1] at homed
  have count := same.fixed.length
  refine ⟨ground.levels.trans count.symm,?_,homed.seats,same.members,nodes,?_⟩
  · rw [count]
    exact ground.listed
  rw [count]
  exact few_bodies state

theorem Page.room (w : Page g p s) : 4 * (units p).length < Usize.max :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 4 (units_length p)) w.small

/-- The loader's table is empty, and detection keeps it short. -/
theorem detected_files (state : Schedule.Settled l a s f k m) (w : Page g p s)
    (noted : Schedule.Detected l a s f m r p u z e) : Filed (units p) e.imports := by
  obtain ⟨_,start⟩ := state.start
  have fresh : Filed (units p) a.reports.imports := (first_reports state.input start).filed
  by_cases way : m.failure = none ∧ reportable z.failure = .ok true
  · obtain ⟨_,call⟩ := noted.1 way
    exact detection_files w.room fresh call
  rw [noted.2 way]
  exact fresh

theorem Choice.refusing (choice : Choice h c) (count : h.bodies.val.length = p.bodies.val.length) :
    Refusing c p.bodies.val.length :=
  ⟨fun e hit => count ▸ choice.owners e hit,choice.refusals⟩

/-- The program before the rewrite has the bodies of the loaded one. -/
theorem chosen_stable (state : Schedule.Chosen l a s f k m g t h c n) :
    Access.Placement.Stable a.program h := by
  obtain ⟨_,_,yes,no⟩ := state.mapped
  have one : Access.Placement.Stable a.program g := by
    by_cases clear : m.failure = none
    · exact Access.Placement.Pass.detected _ _ _ _ _ (yes clear)
    rw [(no clear).2]
    exact .refl _
  by_cases clear : a.structural = none
  · exact one.trans (Access.Placement.Pass.completed _ _ _ _ _ _ _ (state.chosen.1 clear))
  rw [(state.chosen.2 clear).1]
  exact one

end RustM4.Configured.SourceScheduledReports

namespace RustM4.Configured

open Aeneas.Std katlang_kernel SourceScheduledReports SourceScheduledChecks
open SourceScheduledResolution (NarrowRoom FallbackRoom settled_state)

/-- The reports of a selection that finished or stopped at a waiting clause. -/
theorem source_scheduled_announcing (narrow : NarrowRoom) (few : FallbackRoom) (print : Printing)
    (choices : Choices) : Schedule.Announcing := by
  intro l a s f k m g t h c n r p u z state e noted guard
  obtain ⟨clean,_,choice,_⟩ := choices _ _ _ _ _ _ _ _ _ _ _ state.toChosen guard
  have printed := print _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state clean
  obtain ⟨ground,_⟩ := settled_state narrow few state.toSettled clean
  have page := paged state.toSettled ground printed.stable
    (printed.loaded.1.trans printed.nodes).length_le
  have count := (chosen_stable state.toChosen).fixed.length.trans printed.stable.fixed.length.symm
  obtain ⟨o,run,_⟩ := SourceScheduledSettlement.finishes
    (selection_runs page (choice.refusing count) (detected_files state.toSettled page noted))
  exact ⟨o,run⟩

end RustM4.Configured
