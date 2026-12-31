import Proofs.M4.SourceOwnedWritersFrame
import Proofs.M4.SourceAssignmentFrame
import Proofs.M4.SourceClauseJobs
import Proofs.M4.SourceOpenFrame
import Proofs.M4.SourceOpenTransfer

/-! A row puts its scope back before it schedules a property or an
assignment, and nothing comes between the two. Heads, clause families
and open lists schedule no writer at all. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedWriters

open Aeneas.Std katlang_kernel RustM3 parser Access.Root declarations

variable {p : Parser} {P : katlang_kernel.parser.Stack → Prop}

/-! ## Steps that leave the stack alone -/

private theorem complete_groups {scope} :
    Keeps P (groups.Parser.complete_groups p scope) p.stack :=
  still fun _ run => (ParserRoom.Blocks.complete_groups run).2

private theorem output_marker {pos clause} :
    Keeps P (declarations.Parser.output_marker p pos clause) p.stack :=
  still fun ⟨_,_⟩ run => (ParserRoom.Registry.Pass.output_marker run).2.1

private theorem output_body {rows} :
    Keeps P (declarations.Parser.output_body p rows) p.stack :=
  still fun ⟨_,_⟩ run => (ParserRoom.Extent.Pass.output_body run).2

private theorem signature {text root pos} :
    Keeps P (signatures.Parser.signature p text root pos) p.stack :=
  still fun ⟨_,_⟩ run => (ParserRoom.Targets.Repair.signature (P := fun _ => True)
    (fun _ _ => trivial) trivial run).2

private theorem finish_clause {x} : Keeps P (groups.Parser.finish_clause p x) p.stack :=
  still fun _ run => let ⟨_,_,_,_,same,_⟩ := source_clause_jobs run; same

private theorem finish_assignment {text x} :
    Keeps P (assignments.Parser.finish_assignment p text x) p.stack :=
  still fun _ run => (source_assignment_frame run).1

private theorem consume_postfix {kind} :
    Keeps P (patterns.Parser.consume_postfix p kind) p.stack := by
  unfold patterns.Parser.consume_postfix
  writers_walk []

private theorem reserved_literal {stop} :
    Keeps P (declarations.Parser.reserved_literal p stop) p.stack := by
  unfold declarations.Parser.reserved_literal
  writers_walk []

private theorem find_family {start} : Keeps P (groups.Parser.find_family p start) p.stack := by
  unfold groups.Parser.find_family
  writers_walk []

private theorem property {text scope spelling pub marker rows} :
    Keeps P (declarations.Parser.property p text scope spelling pub marker rows) p.stack := by
  rw [declarations.Parser.property.eq_def]
  writers_walk [output_body]

private theorem assignment_target {text} :
    Keeps P (assignments.Parser.assignment_target p text) p.stack := by
  unfold assignments.Parser.assignment_target
  writers_walk []

private theorem targets (text id) : ∀ r t v d s o,
    Keeps P (assignments.Parser.assignment_loop r t v d s o text id) s := by
  apply assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Keeps P (loop r t v d s o) s)
  · frame_admissible
  intro loop ih r t v d s o
  dsimp only
  writers_walk [ih,assignment_target]

/-! ## Heads -/

private theorem finish_head {text start} :
    Keeps Ready (groups.Parser.finish_head p text start) p.stack := by
  unfold groups.Parser.finish_head
  writers_walk [signature,output_marker,find_family]

private theorem schedule_pattern {task} :
    Keeps Ready (patterns.Parser.schedule_pattern p task) p.stack := by
  unfold patterns.Parser.schedule_pattern
  writers_walk []

private theorem pattern_item {i} : Keeps Ready (patterns.Parser.pattern_item p i) p.stack := by
  unfold patterns.Parser.pattern_item
  writers_walk [schedule_pattern]

private theorem begin_head {table pos first close pub} :
    Keeps Ready (groups.Parser.begin_head p table pos first close pub) p.stack := by
  unfold groups.Parser.begin_head
  writers_walk [pattern_item]

/-! ## Rows -/

/-- The marker is read before the job is scheduled, with the scope still on top. -/
private theorem named {text scope pub close} :
    Moves (Held (some scope.body)) Ready
      (declarations.Parser.named p text scope pub close) p.stack := by
  rw [declarations.Parser.named.eq_def]
  writers_walk [begin_head,output_marker]

private theorem assignment {text scope} :
    Moves (Held (some scope.body)) Ready
      (assignments.Parser.assignment p text scope) p.stack := by
  unfold assignments.Parser.assignment
  writers_walk [assignment_target,targets]

private theorem begin_open {scope} : Keeps Ready (opens.Parser.begin_open p scope) p.stack := by
  unfold opens.Parser.begin_open
  writers_walk []

private theorem row {text scope} : Keeps Ready (declarations.Parser.row p text scope) p.stack := by
  unfold declarations.Parser.row
  writers_walk [complete_groups,consume_postfix,begin_open,reserved_literal,assignment,named]

/-! ## Open lists -/

private theorem open_target {o} : Keeps Ready (opens.Parser.open_target p o) p.stack := by
  intro _ run held
  obtain ⟨_,_,list,last⟩ := source_open_frame.2 o run
  have next := (held.push list).free
  rcases last with ⟨_,_,row⟩ | ⟨same,_⟩
  · exact next.push row
  exact (congrArg Ready same).mpr next

private theorem more_targets {text o} :
    Keeps Ready (opens.Parser.more_targets p text o) p.stack := by
  intro _ run held
  obtain ⟨_,_,_,_,_,_,⟨_,target⟩ | ⟨same,_⟩⟩ := source_open_transfer run
  · exact held.push target
  exact (congrArg Ready same).mpr held

theorem bodies {text step} : Keeps Ready (declarations.Parser.parse_body p text step) p.stack := by
  rw [declarations.Parser.parse_body.eq_def]
  cases step with
  | Scope => exact row
  | Assignment => exact finish_assignment
  | Property => exact property
  | Head => exact finish_head
  | Clause => exact finish_clause
  | Target => exact open_target
  | More => exact more_targets

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedWriters
