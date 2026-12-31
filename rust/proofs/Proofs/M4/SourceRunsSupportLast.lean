import Proofs.M4.SourceRunsNesting

/-! The smallest support programs that read the late guard last. -/

open Aeneas Aeneas.Std Result

copy_text support_last_f := RustM4.Required.lateGuards 1 true true false
copy_text support_last_t := RustM4.Required.lateGuards 1 true true true

namespace RustM4.SourceRuns

private theorem last_f_run (x : Host) : answers KernelRuns.text.support_last_f x :=
  everywhere (Q := answers _) (by by_running) x

private theorem last_t_run (x : Host) : answers KernelRuns.text.support_last_t x :=
  everywhere (Q := answers _) (by by_running) x

/-- The reader of the guard comes last. -/
theorem support_last_read (reverse : Bool) :
    Decides (Required.lateGuards 1 true true reverse) true 9 4 := by
  cases reverse
  · exact decides_true KernelRuns.text.support_last_f.same KernelRuns.text.support_last_f.small last_f_run 9 4
  · exact decides_true KernelRuns.text.support_last_t.same KernelRuns.text.support_last_t.small last_t_run 9 4

end RustM4.SourceRuns
