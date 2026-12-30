import Proofs.M4.AbsentAvailable

/-! Isolate the remaining declaration and name checks. The
source path uses the full address relation, with its independent
conditions on patterns, member targets and parent wiring. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel Host.Storage Structural

variable {g : graph.Graph} {l : Loaded}

structure Declarations (g : graph.Graph) : Prop where
  parameters : ∀ a ∈ g.bodies.val, a.parameters.val < g.patterns.val.length
  parents : ∀ a ∈ g.bodies.val, a.parent = none
  aliases : ∀ a ∈ g.bodies.val, ∀ i ref other,
    a.kind = .Alias i ref other → i.val < g.nodes.val.length
  arms : ∀ a ∈ g.bodies.val, ∀ arm ∈ a.arms.val,
    arm.body.val < g.bodies.val.length ∧ arm.patterns.val < g.patterns.val.length
  members : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length
  names : ∀ e ∈ g.nodes.val, ∀ key, e.term = .Read key → key.val < g.names.words.val.length
  patterns : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p

theorem Available.checked (stage : Available l) (rest : Declarations l.program) :
    Addressed l.program l.program.bodies.val.length := by
  refine ⟨stage.patterns,stage.readable.properties,?_,stage.room,le_rfl,?_,rest.members,?_,
    stage.data.items,stage.data.links,rest.patterns⟩
  · simp [stage.levels]
  · intro a hit
    refine ⟨stage.readable.opens a hit,stage.readable.outputs a hit,rest.parameters a hit,
      by simp [rest.parents a hit],?_,rest.arms a hit⟩
    cases kind : a.kind
    case Alias => exact rest.aliases a hit _ _ _ kind
    all_goals exact trivial
  intro e mem
  rcases stage.data.terms e mem with source|fresh
  · exact source
  have named := rest.names e mem
  generalize e.term = term at fresh named ⊢
  cases fresh with
  | read => exact .ordinary (named _ rfl)
  | block valid => exact .ordinary valid
  | call funId row => exact .ordinary ⟨funId,row⟩

def Walk (l : Loaded) : Prop :=
  ∃ reason, preflight.source l.program l.root l.modules.enabled = .ok reason ∧
    (l.root = none → reason = none) ∧
    ∀ id, l.root = some id → ∃ d, Layout l.program .Source d ∧ d.nodes = vertices l.program ∧
      (reason = none ↔ Below d (.Body id) 300) ∧
      (∀ err, reason = some err ↔ SourceFault l.program d (.Body id) l.modules.enabled err)

theorem Available.walk (stage : Available l)
    (edges : Host.Storage.Traversable l.program l.program.bodies.val.length) :
    Walk l := by
  unfold Walk
  cases root : l.root with
  | none => exact ⟨none,rfl,fun _ => rfl,by simp⟩
  | some id =>
    obtain ⟨d,reason,layout,same,answer,exactly,fault⟩ :=
      edges.source id (stage.root id root) l.modules.enabled
    refine ⟨reason,answer,by simp,?_⟩
    intro x hit
    cases Option.some.inj hit
    exact ⟨d,layout,same,exactly,fault⟩

theorem source_check {t cap profile ops policy doc}
    (read : parser.parse t cap profile = .ok doc) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t doc profile ops policy none = .ok l)
    (rest : Declarations l.program) :
    ∃ reason, preflight.source l.program l.root l.modules.enabled = .ok reason ∧
      (l.root = none → reason = none) ∧
      ∀ id, l.root = some id → ∃ d, Layout l.program .Source d ∧ d.nodes = vertices l.program ∧
        (reason = none ↔ Below d (.Body id) 300) ∧
        (∀ err, reason = some err ↔ SourceFault l.program d (.Body id) l.modules.enabled err) := by
  have stage := available read fit run
  exact stage.walk (stage.checked rest).traversable

end RustM4.Configured.Absent
