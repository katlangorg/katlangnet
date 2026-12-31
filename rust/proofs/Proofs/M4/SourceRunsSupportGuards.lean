import Proofs.M4.SourceRunsNesting

/-! The smallest support programs with late guards. -/

open Aeneas Aeneas.Std Result

copy_text support_guards_ff := RustM4.Required.lateGuards 1 false false false
copy_text support_guards_ft := RustM4.Required.lateGuards 1 false false true
copy_text support_guards_tf := RustM4.Required.lateGuards 1 true false false
copy_text support_guards_tt := RustM4.Required.lateGuards 1 true false true

namespace RustM4.SourceRuns

private theorem guards_ff_run (x : Host) : undecides 9 4 KernelRuns.text.support_guards_ff x :=
  everywhere (Q := undecides 9 4 _) (by by_running) x

private theorem guards_ft_run (x : Host) : undecides 9 4 KernelRuns.text.support_guards_ft x :=
  everywhere (Q := undecides 9 4 _) (by by_running) x

private theorem guards_tf_run (x : Host) : answers KernelRuns.text.support_guards_tf x :=
  everywhere (Q := answers _) (by by_running) x

private theorem guards_tt_run (x : Host) : answers KernelRuns.text.support_guards_tt x :=
  everywhere (Q := answers _) (by by_running) x

/-- One link behind a late guard, with and without the second cycle, in both orders. -/
theorem support_counterfactual (keep reverse : Bool) :
    Decides (Required.lateGuards 1 keep false reverse) keep 9 4 := by
  cases keep <;> cases reverse
  · exact decides_false KernelRuns.text.support_guards_ff.same
      KernelRuns.text.support_guards_ff.small guards_ff_run (by decide) (by decide)
  · exact decides_false KernelRuns.text.support_guards_ft.same
      KernelRuns.text.support_guards_ft.small guards_ft_run (by decide) (by decide)
  · exact decides_true KernelRuns.text.support_guards_tf.same
      KernelRuns.text.support_guards_tf.small guards_tf_run 9 4
  · exact decides_true KernelRuns.text.support_guards_tt.same
      KernelRuns.text.support_guards_tt.small guards_tt_run 9 4

end RustM4.SourceRuns
