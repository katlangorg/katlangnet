import Proofs.M4.SourceSharedFallbacksEdits

/-! Heads, clause families and assignments write bodies, patterns and
declarations. None of them stores a dot or waits with one. -/

namespace RustM4.Configured.SourceSharedFallbacks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root declarations
open SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison (State)

variable {a : raw.Tree} {s : katlang_kernel.parser.Stack} {p : Parser} {h : Cell}

/-! ## Assignments -/

private theorem assignment_target {text} :
    Stays h (assignments.Parser.assignment_target p text) p.tree p.stack := by
  unfold assignments.Parser.assignment_target
  shared_walk []

private theorem targets (text id) : ∀ r t v d s o,
    Stays h (assignments.Parser.assignment_loop r t v d s o text id) t s := by
  apply assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Stays h (loop r t v d s o) t s)
  · frame_admissible
  intro loop ih r t v d s o
  dsimp only
  shared_walk [ih,assignment_target]

theorem assignment {text scope} :
    Stays h (assignments.Parser.assignment p text scope) p.tree p.stack := by
  unfold assignments.Parser.assignment
  shared_walk [assignment_target,targets]

private theorem restore (id n) : ∀ t first excess i,
    Stays h (assignments.Parser.recover_targets_loop t id n first excess i) t s := by
  apply assignments.Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i, Stays h (loop t first excess i) t s)
  · frame_admissible
  intro loop ih t first excess i
  dsimp only
  shared_walk [ih]

private theorem recover_targets {id} :
    Stays h (assignments.Parser.recover_targets p id) p.tree p.stack := by
  unfold assignments.Parser.recover_targets
  shared_walk [restore]

private theorem add_bindings (text table id) : ∀ (p : Parser) names distinct i,
    Stays h (assignments.Parser.add_targets_loop p text table id names distinct i)
      p.tree p.stack := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i,
      Stays h (loop p names distinct i) p.tree p.stack)
  · frame_admissible
  intro loop ih p names distinct i
  dsimp only
  shared_walk [ih]

private theorem add_targets {text table id} :
    Stays h (assignments.Parser.add_targets p text table id) p.tree p.stack := by
  unfold assignments.Parser.add_targets
  shared_walk [add_bindings]

theorem finish_assignment {text x} :
    Stays h (assignments.Parser.finish_assignment p text x) p.tree p.stack := by
  unfold assignments.Parser.finish_assignment
  shared_walk [recover_targets,add_targets]

/-! ## Heads -/

private theorem output_marker {pos clause} :
    Stays h (declarations.Parser.output_marker p pos clause) p.tree p.stack := by
  unfold declarations.Parser.output_marker
  shared_walk []

private theorem signature {text root pos} :
    Stays h (signatures.Parser.signature p text root pos) p.tree p.stack := by
  rintro ⟨_,q⟩ call
  have stable : ParserRoom.Targets.Repair.Stable fun t => Moves h p.tree p.stack t p.stack :=
    fun h step => h.trans (rebind _ step)
  obtain ⟨kept,same⟩ := ParserRoom.Targets.Repair.signature stable (.edit rfl) call
  exact same ▸ kept

private theorem find_family {start} :
    Stays h (groups.Parser.find_family p start) p.tree p.stack := by
  unfold groups.Parser.find_family
  shared_walk []

theorem finish_head {text start} :
    Stays h (groups.Parser.finish_head p text start) p.tree p.stack := by
  unfold groups.Parser.finish_head
  shared_walk [signature,output_marker,find_family]

private theorem schedule_pattern {task} :
    Stays h (patterns.Parser.schedule_pattern p task) p.tree p.stack := by
  unfold patterns.Parser.schedule_pattern
  shared_walk []

private theorem pattern_item {i} : Stays h (patterns.Parser.pattern_item p i) p.tree p.stack := by
  unfold patterns.Parser.pattern_item
  shared_walk [schedule_pattern]

private theorem begin_head {table pos first close pub} :
    Stays h (groups.Parser.begin_head p table pos first close pub) p.tree p.stack := by
  unfold groups.Parser.begin_head
  shared_walk [pattern_item]

theorem named {text scope pub close} :
    Stays h (declarations.Parser.named p text scope pub close) p.tree p.stack := by
  rw [declarations.Parser.named.eq_def]
  shared_walk [begin_head,output_marker]

/-! ## Members and clause families -/

/-- Whatever is written through the borrowed family, only the group table changes. -/
private theorem then_clauses {β : Type} [State β] {id}
    {k : raw.Clauses → (raw.Clauses → raw.Tree) → Result β}
    (tail : ∀ c back, (∀ x, Moves h a s (back x) s) → Stays h (k c back) a s) :
    Stays h (Aeneas.Std.bind (groups.Tree.clauses_mut a id) (Aeneas.Std.uncurry k)) a s := by
  intro r call
  obtain ⟨⟨c,back⟩,edit,rest⟩ := returned call
  refine tail c back (fun _ => ?_) r rest
  rw [groups.Tree.clauses_mut] at edit
  obtain ⟨⟨_,_⟩,_,edit⟩ := returned edit
  obtain ⟨⟨o,_⟩,_,edit⟩ := returned edit
  cases o
  · simp at edit
  cases Result.ok_injective edit
  exact .edit rfl

private theorem output_body {rows} :
    Stays h (declarations.Parser.output_body p rows) p.tree p.stack := by
  unfold declarations.Parser.output_body
  shared_walk []

theorem property {text scope spelling pub marker rows} :
    Stays h (declarations.Parser.property p text scope spelling pub marker rows)
      p.tree p.stack := by
  rw [declarations.Parser.property.eq_def]
  shared_walk [output_body]

theorem finish_clause {x} : Stays h (groups.Parser.finish_clause p x) p.tree p.stack := by
  unfold groups.Parser.finish_clause
  shared_walk [then_clauses,output_body]

private theorem check_arities {id ref output} :
    Stays h (groups.Parser.check_arities p id ref output) p.tree p.stack := by
  unfold groups.Parser.check_arities
  shared_walk []

private theorem complete_group {id} :
    Stays h (groups.Parser.complete_group p id) p.tree p.stack := by
  unfold groups.Parser.complete_group
  shared_walk [then_clauses,check_arities]

private theorem close_groups (b table place items opens n) : ∀ r t v c s o i,
    Stays h (groups.Parser.complete_groups_loop r t v c s o b table place items opens n i) t s := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b table place items opens n
    (motive := fun loop => ∀ r t v c s o i, Stays h (loop r t v c s o i) t s)
  · frame_admissible
  intro loop ih r t v c s o i
  dsimp only
  shared_walk [ih,complete_group]

theorem complete_groups {scope} :
    Stays h (groups.Parser.complete_groups p scope) p.tree p.stack := by
  unfold groups.Parser.complete_groups
  shared_walk [close_groups]

end RustM4.Configured.SourceSharedFallbacks
