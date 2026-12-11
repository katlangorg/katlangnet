import LanguageSpecCases

namespace KatLang.SupplyTimeClassificationGuards

open LanguageSpecCases

-- Use the canonical elaborated Option S programs. The final state counts effects even if a run
-- performs one after computing its last visible tick value, for example during list materialization.
private def ticks (program : ProgramCase) : Nat :=
  ((runCountedM program.expr program.rootRows).runState EvalState.empty).2.tickCounter

#guard ticks case_runtime_alias_map_callback_projects_when_applied == 3
#guard ticks case_runtime_alias_forwarded_callable_projects_when_called == 3
#guard ticks case_loop_step_extension_runtime_alias_projects_when_the_step_runs == 3

-- The inline `.Algorithm` step (owner decision 2026-12-09, Option 2): its route waits for the first
-- iteration (`NeedPlan.loopDefersRoute`), whatever its receiver (Option 1, below). Unused, the
-- receiver's `tick()` never runs (1 tick; 2 before, when the setup ran it). Running, the receiver's
-- `tick()` follows the count's (3 ticks either way; the case's value S[2, 3], S[3, 3] before, shows
-- the order). Failing, the receiver fails after the count's `tick()` (2 ticks; 1 before, when the
-- setup failed before the count).
#guard ticks case_loop_step_inline_algorithm_setup_projects_nothing == 1
#guard ticks case_loop_step_inline_algorithm_projects_when_the_step_runs == 3
#guard ticks case_loop_step_inline_algorithm_failing_receiver_fails_at_the_first_iteration == 2

-- An `.Algorithm` step whose receiver is a parameter (owner decision 2026-12-09, Option 1): the member
-- check of `G(x) = { public Algorithm = x; 0 }` waits for the first iteration, so a loop with no
-- iteration runs nothing and a counted loop's `tick()` runs before the refusal (1 tick). The spellings
-- whose receiver is the declaration `G` itself — dotted, grouped, through the reference `R = G` and
-- through the callable alias `A = G.Algorithm` — read the member where no call of `G` can be active:
-- the owner decision of 2026-12-09 (Option B) refuses them before anything runs (`neverPassingReads`),
-- so their cases are front-end rejections with no Lean program, and no `tick()` of theirs runs.
#guard ticks case_loop_step_algorithm_member_check_dotted_through_parameter_zero_iterations == 0
#guard ticks case_loop_step_algorithm_member_check_dotted_through_parameter_one_iteration == 0
#guard ticks case_loop_step_algorithm_member_check_dotted_through_parameter_counted == 1

end KatLang.SupplyTimeClassificationGuards
