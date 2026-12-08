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
#guard ticks case_loop_step_inline_algorithm_route_projects_receiver_at_setup == 2

end KatLang.SupplyTimeClassificationGuards
