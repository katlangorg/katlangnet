import Proofs.M4.SourceOwnedListEdits

/-! A declaration allocates a bundle for its rows. The job that finishes
the declaration consumes it, usually as the output of a new body. A sole
braced row supplies its own body, and the bundle is then dropped. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList

open Aeneas.Std katlang_kernel RustM3 parser Access.Root declarations

variable {a : raw.Tree} {s : katlang_kernel.parser.Stack} {p : Parser} {ks : List raw.Bundle}
  {xs : List Action}

/-! ## Assignments -/

private theorem assignment_target {text} :
    Stays (assignments.Parser.assignment_target p text) p.tree p.stack := by
  unfold assignments.Parser.assignment_target
  owns_walk []

private theorem targets (text id) : ∀ r t v d s o,
    Stays (assignments.Parser.assignment_loop r t v d s o text id) t s := by
  apply assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Stays (loop r t v d s o) t s)
  · frame_admissible
  intro loop ih r t v d s o
  dsimp only
  owns_walk [ih,assignment_target]

theorem assignment {text scope} :
    Stays (assignments.Parser.assignment p text scope) p.tree p.stack := by
  unfold assignments.Parser.assignment
  owns_walk [assignment_target,targets]

private theorem restore (id n) : ∀ t first excess i, Returns (fun r => Edit t r.1)
    (assignments.Parser.recover_targets_loop t id n first excess i) := by
  apply assignments.Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i, Returns (fun r => Edit t r.1)
      (loop t first excess i))
  · frame_admissible
  intro loop ih t first excess i
  dsimp only
  split
  · refine then_skip fun _ => then_known (Q := fun r => Edit t r.1) ?_ fun ⟨_,_,_⟩ step =>
      then_skip fun _ _ call => step.trans (ih _ _ _ _ _ call)
    split
    · exact done (.refl _)
    · split
      · exact then_known rebind fun _ step => done step
      exact then_skip fun _ => done (.refl _)
    exact done (.refl _)
  exact done (.refl _)

private theorem recover_targets {id} :
    Stays (assignments.Parser.recover_targets p id) p.tree p.stack := by
  unfold assignments.Parser.recover_targets
  owns_walk [restore]

private theorem add_bindings (text table id) : ∀ (p : Parser) names distinct i,
    Stays (assignments.Parser.add_targets_loop p text table id names distinct i)
      p.tree p.stack := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i,
      Stays (loop p names distinct i) p.tree p.stack)
  · frame_admissible
  intro loop ih p names distinct i
  dsimp only
  owns_walk [ih]

private theorem add_targets {text table id} :
    Stays (assignments.Parser.add_targets p text table id) p.tree p.stack := by
  unfold assignments.Parser.add_targets
  owns_walk [add_bindings]

theorem finish_assignment {text} {x : assignments.Assignment}
    (h : Held p.tree p.stack (x.rows :: ks) xs) :
    Leaves ks (assignments.Parser.finish_assignment p text x) := by
  unfold assignments.Parser.finish_assignment
  owns_walk [recover_targets,add_targets]

/-! ## Heads -/

private theorem output_marker {pos clause} :
    Stays (declarations.Parser.output_marker p pos clause) p.tree p.stack := by
  unfold declarations.Parser.output_marker
  owns_walk []

private theorem signature {text root pos} :
    Stays (signatures.Parser.signature p text root pos) p.tree p.stack := by
  rintro hs xs h ⟨_,q⟩ call
  have stable : ParserRoom.Targets.Repair.Stable fun t => Held t p.stack hs xs :=
    fun h step => h.edit (rebind _ step)
  obtain ⟨kept,same⟩ := ParserRoom.Targets.Repair.signature stable h call
  exact ⟨xs,show Held q.tree q.stack hs xs from same ▸ kept⟩

private theorem find_family {start} :
    Stays (groups.Parser.find_family p start) p.tree p.stack := by
  unfold groups.Parser.find_family
  owns_walk []

theorem finish_head {text start} :
    Stays (groups.Parser.finish_head p text start) p.tree p.stack := by
  unfold groups.Parser.finish_head
  owns_walk [signature,output_marker,find_family]

private theorem schedule_pattern {task} :
    Stays (patterns.Parser.schedule_pattern p task) p.tree p.stack := by
  unfold patterns.Parser.schedule_pattern
  owns_walk []

private theorem pattern_item {i} : Stays (patterns.Parser.pattern_item p i) p.tree p.stack := by
  unfold patterns.Parser.pattern_item
  owns_walk [schedule_pattern]

private theorem begin_head {table pos first close pub} :
    Stays (groups.Parser.begin_head p table pos first close pub) p.tree p.stack := by
  unfold groups.Parser.begin_head
  owns_walk [pattern_item]

theorem named {text scope pub close} :
    Stays (declarations.Parser.named p text scope pub close) p.tree p.stack := by
  rw [declarations.Parser.named.eq_def]
  owns_walk [begin_head,output_marker]

/-! ## Members and clause families -/

/-- Whatever is written through the borrowed family, only the group table changes. -/
private theorem then_clauses {β : Type} {P : β → Prop} {id}
    {f : raw.Clauses → (raw.Clauses → raw.Tree) → Result β} (h : Held a s ks xs)
    (tail : ∀ c back, (∀ x, Held (back x) s ks xs) → Returns P (f c back)) :
    Returns P (Aeneas.Std.bind (groups.Tree.clauses_mut a id) (Aeneas.Std.uncurry f)) := by
  refine then_known (Q := fun r => ∀ x, Held (r.2 x) s ks xs) ?_ fun ⟨c,back⟩ => tail c back
  rintro ⟨c,back⟩ edit x
  rw [groups.Tree.clauses_mut] at edit
  obtain ⟨⟨_,_⟩,_,edit⟩ := returned edit
  obtain ⟨⟨o,_⟩,_,edit⟩ := returned edit
  cases o
  · simp at edit
  cases Result.ok_injective edit
  exact h.groups

/-- A sole braced row supplies its own body. Otherwise a new body takes the rows. -/
private theorem output_body {rows} (h : Held p.tree p.stack (rows :: ks) xs) :
    Leaves ks (declarations.Parser.output_body p rows) := by
  unfold declarations.Parser.output_body
  owns_walk []

theorem property {text scope spelling pub marker rows}
    (h : Held p.tree p.stack (rows :: ks) xs) :
    Leaves ks (declarations.Parser.property p text scope spelling pub marker rows) := by
  rw [declarations.Parser.property.eq_def]
  refine then_pair (output_body h) fun _ _ _ _ => ?_
  owns_walk []

theorem finish_clause {x : groups.Pending} (h : Held p.tree p.stack (x.rows :: ks) xs) :
    Leaves ks (groups.Parser.finish_clause p x) := by
  unfold groups.Parser.finish_clause
  refine then_skip fun _ => then_pair (output_body h) fun _ _ _ _ => ?_
  owns_walk [then_clauses]

private theorem check_arities {id ref output} :
    Stays (groups.Parser.check_arities p id ref output) p.tree p.stack := by
  unfold groups.Parser.check_arities
  owns_walk []

private theorem complete_group {id} : Stays (groups.Parser.complete_group p id) p.tree p.stack := by
  unfold groups.Parser.complete_group
  owns_walk [then_clauses,check_arities]

private theorem close_groups (b table place items opens n) : ∀ r t v c s o i,
    Stays (groups.Parser.complete_groups_loop r t v c s o b table place items opens n i) t s := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b table place items opens n
    (motive := fun loop => ∀ r t v c s o i, Stays (loop r t v c s o i) t s)
  · frame_admissible
  intro loop ih r t v c s o i
  dsimp only
  owns_walk [ih,complete_group]

theorem complete_groups {scope} :
    Stays (groups.Parser.complete_groups p scope) p.tree p.stack := by
  unfold groups.Parser.complete_groups
  owns_walk [close_groups]

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList
