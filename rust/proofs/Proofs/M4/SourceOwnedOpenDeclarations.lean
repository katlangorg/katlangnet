import Proofs.M4.AssignmentRepair
import Proofs.M4.SourceOwnedOpenEdits

/-! A property, a clause and an assignment each start a new row list. The
list waits in a frame and then becomes the output of a new scope. If its
only row is a block, that block is reused and the list is given up. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen

open Aeneas.Std katlang_kernel RustM3 parser Access.Root declarations
open SourceOwnedComparison (State)

variable {a : raw.Tree} {s : katlang_kernel.parser.Stack} {p : Parser} {i : raw.Bundle}
  {ds : List raw.Body} {gs ks : List raw.Bundle}

/-! ## Assignments -/

private theorem assignment_target {text} :
    Stays ds gs [] (assignments.Parser.assignment_target p text) p.tree p.stack := by
  unfold assignments.Parser.assignment_target
  owned_walk []

private theorem targets (text id) : ∀ r t v d s o,
    Stays ds gs [] (assignments.Parser.assignment_loop r t v d s o text id) t s := by
  apply assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Stays ds gs [] (loop r t v d s o) t s)
  · frame_admissible
  intro loop ih r t v d s o
  dsimp only
  owned_walk [ih,assignment_target]

theorem assignment {text} {scope : ScopeState} (own : scope.body ∈ ds) :
    Stays ds gs [] (assignments.Parser.assignment p text scope) p.tree p.stack := by
  unfold assignments.Parser.assignment
  owned_walk [assignment_target,targets]

private theorem restore (id n) : ∀ t first excess i,
    Stays ds gs [] (assignments.Parser.recover_targets_loop t id n first excess i) t s := by
  apply assignments.Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i, Stays ds gs [] (loop t first excess i) t s)
  · frame_admissible
  intro loop ih t first excess i
  dsimp only
  owned_walk [ih]

private theorem recover_targets {id} :
    Stays ds gs [] (assignments.Parser.recover_targets p id) p.tree p.stack := by
  unfold assignments.Parser.recover_targets
  owned_walk [restore]

private theorem add_bindings (text table id) : ∀ (p : Parser) names distinct i,
    Stays ds gs [] (assignments.Parser.add_targets_loop p text table id names distinct i)
      p.tree p.stack := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i,
      Stays ds gs [] (loop p names distinct i) p.tree p.stack)
  · frame_admissible
  intro loop ih p names distinct i
  dsimp only
  owned_walk [ih]

private theorem add_targets {text table id} :
    Stays ds gs [] (assignments.Parser.add_targets p text table id) p.tree p.stack := by
  unfold assignments.Parser.add_targets
  owned_walk [add_bindings]

theorem finish_assignment {text} {x : assignments.Assignment} :
    Stays ds gs [x.rows] (assignments.Parser.finish_assignment p text x) p.tree p.stack := by
  unfold assignments.Parser.finish_assignment
  owned_walk [recover_targets,add_targets]

/-! ## Heads -/

private theorem output_marker {pos clause} :
    Stays ds gs [] (declarations.Parser.output_marker p pos clause) p.tree p.stack := by
  unfold declarations.Parser.output_marker
  owned_walk []

private theorem signature {text root pos} :
    Stays ds gs [] (signatures.Parser.signature p text root pos) p.tree p.stack := by
  rintro ⟨_,q⟩ call
  have stable : ParserRoom.Targets.Repair.Stable fun t =>
      Moves ds gs [] p.tree p.stack t p.stack :=
    fun h step => h.trans (rebind _ step)
  obtain ⟨kept,same⟩ := ParserRoom.Targets.Repair.signature stable (.edit rfl rfl rfl le_rfl) call
  exact same ▸ kept

private theorem find_family {start} :
    Stays ds gs [] (groups.Parser.find_family p start) p.tree p.stack := by
  unfold groups.Parser.find_family
  owned_walk []

theorem finish_head {text start} :
    Stays ds gs [] (groups.Parser.finish_head p text start) p.tree p.stack := by
  unfold groups.Parser.finish_head
  owned_walk [signature,output_marker,find_family]

private theorem schedule_pattern {task} :
    Stays ds gs [] (patterns.Parser.schedule_pattern p task) p.tree p.stack := by
  unfold patterns.Parser.schedule_pattern
  owned_walk []

private theorem pattern_item {i} :
    Stays ds gs [] (patterns.Parser.pattern_item p i) p.tree p.stack := by
  unfold patterns.Parser.pattern_item
  owned_walk [schedule_pattern]

private theorem begin_head {table pos first close pub} :
    Stays ds gs [] (groups.Parser.begin_head p table pos first close pub) p.tree p.stack := by
  unfold groups.Parser.begin_head
  owned_walk [pattern_item]

theorem named {text pub close} {scope : ScopeState} (own : scope.body ∈ ds) :
    Stays ds gs [] (declarations.Parser.named p text scope pub close) p.tree p.stack := by
  rw [declarations.Parser.named.eq_def]
  owned_walk [begin_head,output_marker]

/-! ## Members and clause families -/

/-- Whatever is written through the borrowed family, only the group table changes. -/
private theorem then_clauses {β : Type} [State β] {id}
    {k : raw.Clauses → (raw.Clauses → raw.Tree) → Result β}
    (tail : ∀ c back, (∀ x, Moves ds gs [] a s (back x) s) → Stays ds gs ks (k c back) a s) :
    Stays ds gs ks (Aeneas.Std.bind (groups.Tree.clauses_mut a id) (Aeneas.Std.uncurry k)) a s := by
  intro r call
  obtain ⟨⟨c,back⟩,edit,rest⟩ := returned call
  refine tail c back (fun _ => ?_) r rest
  rw [groups.Tree.clauses_mut] at edit
  obtain ⟨⟨_,_⟩,_,edit⟩ := returned edit
  obtain ⟨⟨o,_⟩,_,edit⟩ := returned edit
  cases o
  · simp at edit
  cases Result.ok_injective edit
  exact .edit rfl rfl rfl le_rfl

private theorem output_body :
    Stays ds gs [i] (declarations.Parser.output_body p i) p.tree p.stack := by
  unfold declarations.Parser.output_body
  owned_walk []

theorem property {text scope spelling pub marker} :
    Stays ds gs [i] (declarations.Parser.property p text scope spelling pub marker i)
      p.tree p.stack := by
  rw [declarations.Parser.property.eq_def]
  refine then_spent_pair (first := output_body) (tail := fun _ _ => ?_)
  owned_walk []

theorem finish_clause {x : groups.Pending} :
    Stays ds gs [x.rows] (groups.Parser.finish_clause p x) p.tree p.stack := by
  unfold groups.Parser.finish_clause
  refine then_skip fun _ => then_spent_pair (first := output_body) (tail := fun _ _ => ?_)
  owned_walk [then_clauses]

private theorem check_arities {id ref output} :
    Stays ds gs [] (groups.Parser.check_arities p id ref output) p.tree p.stack := by
  unfold groups.Parser.check_arities
  owned_walk []

private theorem complete_group {id} :
    Stays ds gs [] (groups.Parser.complete_group p id) p.tree p.stack := by
  unfold groups.Parser.complete_group
  owned_walk [then_clauses,check_arities]

private theorem close_groups (b table place items opens n) : ∀ r t v c s o i,
    Stays ds gs [] (groups.Parser.complete_groups_loop r t v c s o b table place items opens n i)
      t s := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b table place items opens n
    (motive := fun loop => ∀ r t v c s o i, Stays ds gs [] (loop r t v c s o i) t s)
  · frame_admissible
  intro loop ih r t v c s o i
  dsimp only
  owned_walk [ih,complete_group]

theorem complete_groups {scope} :
    Stays ds gs [] (groups.Parser.complete_groups p scope) p.tree p.stack := by
  unfold groups.Parser.complete_groups
  owned_walk [close_groups]

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen
