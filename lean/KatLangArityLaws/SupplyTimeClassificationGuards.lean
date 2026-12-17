import LanguageSpecCases

namespace KatLang.SupplyTimeClassificationGuards

open LanguageSpecCases

-- Use the canonical elaborated Option S programs. The final state counts effects even if a run
-- performs one after computing its last visible tick value, for example during list materialization.
private def finalTicks (outcome : EvalOutcome CountedResult) (state : EvalState) : Option Nat :=
  outcome.completed?.map fun _ => state.tickCounter

#guard finalTicks .incomplete EvalState.empty == none
#guard finalTicks (.error .divByZero) EvalState.empty == some 0

private def ticks (program : ProgramCase) : Option Nat :=
  let (outcome, state) := (runCountedM program.expr program.rootRows).runState EvalState.empty
  finalTicks outcome state

#guard ticks case_runtime_alias_map_callback_projects_when_applied == some 3
#guard ticks case_runtime_alias_forwarded_callable_projects_when_called == some 3
#guard ticks case_loop_step_extension_runtime_alias_projects_when_the_step_runs == some 3

-- The `.Algorithm` step: its selection waits for the first iteration that calls it
-- (`NeedPlan.loopDefersRoute`), because on a miss `Algorithm` takes the callee of a call reference,
-- which starts the loop from the arguments as a member does (owner decision 2026-12-10, C2-1). Unused,
-- the receiver's `tick()` never runs (1 tick). Running, the receiver's `tick()` follows the count's (3
-- ticks; the case's value S[2, 3] shows the order). Failing, the receiver fails after the count's
-- `tick()` (2 ticks).
#guard ticks case_loop_step_inline_algorithm_setup_projects_nothing == some 1
#guard ticks case_loop_step_inline_algorithm_projects_when_the_step_runs == some 3
#guard ticks case_loop_step_inline_algorithm_failing_receiver_fails_at_the_first_iteration == some 2

-- One timing rule for every member name (owner decision 2026-12-10, C2-1): a selection is decided
-- when a supply depends on it, and the selected member's access is checked when an iteration calls
-- the step. `G(x) = { public F(z) = z + x; 0 }` (or the member `Algorithm(z)`) read through the
-- runtime receiver `y` of `Use(G)`: a loop with no iteration checks nothing, one iteration refuses the
-- member, and a counted loop's `tick()` runs before the refusal (1 tick), dotted and grouped alike. A
-- static path to that member (`G.F(1)`, `G.Algorithm(1)`, through `R = G` or `A = G.Algorithm`) can
-- never pass its access check where it is written, so the owner decision of 2026-12-09 (Option B)
-- refuses it before anything runs (`neverPassingReads`): its case is a front-end rejection with no
-- Lean program, and no `tick()` of it runs.
#guard ticks case_loop_step_member_check_runtime_receiver_dotted_zero_iterations == some 0
#guard ticks case_loop_step_member_check_runtime_receiver_grouped_zero_iterations == some 0
#guard ticks case_loop_step_member_check_runtime_receiver_dotted_one_iteration == some 0
#guard ticks case_loop_step_member_check_runtime_receiver_grouped_one_iteration == some 0
#guard ticks case_loop_step_member_check_runtime_receiver_dotted_counted == some 1
#guard ticks case_loop_step_member_check_runtime_receiver_grouped_counted == some 1
#guard ticks case_loop_step_algorithm_member_check_runtime_receiver_dotted_zero_iterations == some 0
#guard ticks case_loop_step_algorithm_member_check_runtime_receiver_grouped_zero_iterations == some 0
#guard ticks case_loop_step_algorithm_member_check_runtime_receiver_dotted_one_iteration == some 0
#guard ticks case_loop_step_algorithm_member_check_runtime_receiver_grouped_one_iteration == some 0
#guard ticks case_loop_step_algorithm_member_check_runtime_receiver_dotted_counted == some 1
#guard ticks case_loop_step_algorithm_member_check_runtime_receiver_grouped_counted == some 1

-- A dotted step over a runtime receiver whose selection decides the initial state evaluates the
-- receiver while the loop is set up (`Mark`'s `tick()`), the grouped spelling only when an iteration
-- calls the step; the member `Step(z) = z + k` that `Box(0)` cannot call outside a call of `Box` is
-- refused only at the first iteration (Review-C0/C1), after a counted loop's `tick()`.
#guard ticks case_loop_step_member_selection_reads_a_runtime_receiver_at_the_setup == some 2
#guard ticks case_loop_step_grouped_member_step_reads_its_receiver_at_the_first_iteration == some 1
#guard ticks case_loop_step_grouped_algorithm_step_reads_its_receiver_at_the_first_iteration == some 1
#guard ticks case_loop_step_member_access_is_checked_at_the_first_iteration_zero_iterations == some 2
#guard ticks case_loop_step_member_access_is_checked_at_the_first_iteration_one_iteration == some 1
#guard ticks case_loop_step_member_access_is_checked_at_the_first_iteration_counted == some 2

-- The unchanged extension controls: `y` is evaluated once (1), before the row's `tick()` (2); the
-- grouped step never evaluates it with zero iterations, and the iteration that calls the unknown
-- extension `Nope` fails before anything evaluates it.
#guard ticks case_loop_step_runtime_receiver_extension_zero_iterations == some 2
#guard ticks case_loop_step_runtime_receiver_extension_one_iteration == some 2
#guard ticks case_loop_step_runtime_receiver_grouped_extension_zero_iterations == some 1
#guard ticks case_loop_step_runtime_receiver_unknown_name_zero_iterations == some 2
#guard ticks case_loop_step_runtime_receiver_unknown_name_one_iteration == some 0

-- D1 and D2 (C2-1): the alias `A = R.Algorithm` selects `Box(0)`'s declared member through `R = y`;
-- `Mark`'s `tick()` runs once.
#guard ticks case_runtime_alias_declared_member_is_the_captured_callee == some 1
#guard ticks case_runtime_alias_declared_member_after_a_projection_and_an_unused_loop == some 1

end KatLang.SupplyTimeClassificationGuards
