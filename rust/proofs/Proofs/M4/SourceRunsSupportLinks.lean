import Proofs.M4.SourceRunsNesting

/-! The smallest support programs with fixed links. -/

open Aeneas Aeneas.Std Result

copy_text support_links_ff := RustM4.Required.fixedLinks 1 false false
copy_text support_links_ft := RustM4.Required.fixedLinks 1 false true
copy_text support_links_tf := RustM4.Required.fixedLinks 1 true false
copy_text support_links_tt := RustM4.Required.fixedLinks 1 true true

namespace RustM4.SourceRuns

private theorem links_ff_run (x : Host) : undecides 7 3 KernelRuns.text.support_links_ff x :=
  everywhere (Q := undecides 7 3 _) (by by_running) x

private theorem links_ft_run (x : Host) : undecides 7 3 KernelRuns.text.support_links_ft x :=
  everywhere (Q := undecides 7 3 _) (by by_running) x

private theorem links_tf_run (x : Host) : answers KernelRuns.text.support_links_tf x :=
  everywhere (Q := answers _) (by by_running) x

private theorem links_tt_run (x : Host) : answers KernelRuns.text.support_links_tt x :=
  everywhere (Q := answers _) (by by_running) x

/-- One link, with and without the second cycle, in both orders. -/
theorem support_links (keep reverse : Bool) :
    Decides (Required.fixedLinks 1 keep reverse) keep 7 3 := by
  cases keep <;> cases reverse
  · exact decides_false KernelRuns.text.support_links_ff.same KernelRuns.text.support_links_ff.small
      links_ff_run (by decide) (by decide)
  · exact decides_false KernelRuns.text.support_links_ft.same KernelRuns.text.support_links_ft.small
      links_ft_run (by decide) (by decide)
  · exact decides_true KernelRuns.text.support_links_tf.same KernelRuns.text.support_links_tf.small
      links_tf_run 7 3
  · exact decides_true KernelRuns.text.support_links_tt.same KernelRuns.text.support_links_tt.small
      links_tt_run 7 3

end RustM4.SourceRuns
