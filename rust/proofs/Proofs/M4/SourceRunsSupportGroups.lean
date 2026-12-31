import Proofs.M4.SourceRunsNesting

/-! The smallest support programs with settled groups. -/

open Aeneas Aeneas.Std Result

copy_text support_groups_f := RustM4.Required.settledGroups 1 false
copy_text support_groups_t := RustM4.Required.settledGroups 1 true
copy_text support_tail_ff := RustM4.Required.passiveReaders 1 false false
copy_text support_tail_ft := RustM4.Required.passiveReaders 1 false true
copy_text support_tail_tf := RustM4.Required.passiveReaders 1 true false
copy_text support_tail_tt := RustM4.Required.passiveReaders 1 true true

namespace RustM4.SourceRuns

private theorem groups_f_run (x : Host) : undecides 5 2 KernelRuns.text.support_groups_f x :=
  everywhere (Q := undecides 5 2 _) (by by_running) x

private theorem groups_t_run (x : Host) : undecides 5 2 KernelRuns.text.support_groups_t x :=
  everywhere (Q := undecides 5 2 _) (by by_running) x

private theorem tail_ff_run (x : Host) : undecides 5 2 KernelRuns.text.support_tail_ff x :=
  everywhere (Q := undecides 5 2 _) (by by_running) x

private theorem tail_ft_run (x : Host) : undecides 5 2 KernelRuns.text.support_tail_ft x :=
  everywhere (Q := undecides 5 2 _) (by by_running) x

private theorem tail_tf_run (x : Host) : undecides 5 2 KernelRuns.text.support_tail_tf x :=
  everywhere (Q := undecides 5 2 _) (by by_running) x

private theorem tail_tt_run (x : Host) : undecides 5 2 KernelRuns.text.support_tail_tt x :=
  everywhere (Q := undecides 5 2 _) (by by_running) x

/-- One group in both orders. -/
theorem support_groups (reverse : Bool) :
    Decides (Required.settledGroups 1 reverse) false 5 2 := by
  cases reverse
  · exact decides_false KernelRuns.text.support_groups_f.same KernelRuns.text.support_groups_f.small
      groups_f_run (by decide) (by decide)
  · exact decides_false KernelRuns.text.support_groups_t.same KernelRuns.text.support_groups_t.small
      groups_t_run (by decide) (by decide)

/-- One group with a passive reader, in both orders. -/
theorem support_tail (allGroups reverse : Bool) :
    Decides (Required.passiveReaders 1 allGroups reverse) false 5 2 := by
  cases allGroups <;> cases reverse
  · exact decides_false KernelRuns.text.support_tail_ff.same KernelRuns.text.support_tail_ff.small
      tail_ff_run (by decide) (by decide)
  · exact decides_false KernelRuns.text.support_tail_ft.same KernelRuns.text.support_tail_ft.small
      tail_ft_run (by decide) (by decide)
  · exact decides_false KernelRuns.text.support_tail_tf.same KernelRuns.text.support_tail_tf.small
      tail_tf_run (by decide) (by decide)
  · exact decides_false KernelRuns.text.support_tail_tt.same KernelRuns.text.support_tail_tt.small
      tail_tt_run (by decide) (by decide)

end RustM4.SourceRuns
