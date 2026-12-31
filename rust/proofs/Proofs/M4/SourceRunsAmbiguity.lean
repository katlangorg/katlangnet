import Proofs.M4.SourceRunsAmbiguityOpen
import Proofs.M4.SourceRunsAmbiguityFixed

/-! MOD-10 for a name with two providers. -/

open Aeneas Aeneas.Std Result

namespace RustM4.SourceRuns

open katlang_kernel

theorem ambiguity_timing : ∀ (cap : Usize), ∀ row ∈ ["x","~x","x~"], ∀ dot changeable supplied : Bool,
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ resource a,
      t.val = RustM2.Encoding.units (Required.ambiguityText row dot changeable) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat"
        (if supplied then "public k = 5" else "public Other = 5") ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.AmbiguityTiming a cap.val row dot changeable ∧
      ∃ pending, a.modules.deferred.val = [pending] ∧
        (changeable = true → ∃ b,
          materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterAmbiguity b cap.val row dot supplied pending.body) := by
  intro cap row mem dot changeable supplied
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> cases dot <;> cases changeable <;> cases supplied
  · exact kept_case KernelRuns.text.kept_x_f.same KernelRuns.text.kept_x_f.small KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.fixed_x_f.length (by decide) kept_x_f_f cap
  · exact kept_case KernelRuns.text.kept_x_f.same KernelRuns.text.kept_x_f.small KernelRuns.text.module_t.same
      KernelRuns.text.module_t.small KernelRuns.text.fixed_x_f.length (by decide) kept_x_f_t cap
  · exact moved_free KernelRuns.text.moved_x_f.same KernelRuns.text.moved_x_f.small
      KernelRuns.text.conflict_x_f.length
      (by decide) moved_x_f_f cap
  · exact moved_bound KernelRuns.text.moved_x_f.same KernelRuns.text.moved_x_f.small moved_x_f_t cap
  · exact kept_case KernelRuns.text.kept_x_t.same KernelRuns.text.kept_x_t.small KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.fixed_x_t.length (by decide) kept_x_t_f cap
  · exact kept_case KernelRuns.text.kept_x_t.same KernelRuns.text.kept_x_t.small KernelRuns.text.module_t.same
      KernelRuns.text.module_t.small KernelRuns.text.fixed_x_t.length (by decide) kept_x_t_t cap
  · exact moved_free KernelRuns.text.moved_x_t.same KernelRuns.text.moved_x_t.small
      KernelRuns.text.conflict_x_t.length
      (by decide) moved_x_t_f cap
  · exact moved_bound KernelRuns.text.moved_x_t.same KernelRuns.text.moved_x_t.small moved_x_t_t cap
  · exact kept_case KernelRuns.text.kept_px_f.same KernelRuns.text.kept_px_f.small
      KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.fixed_px_f.length (by decide) kept_px_f_f cap
  · exact kept_case KernelRuns.text.kept_px_f.same KernelRuns.text.kept_px_f.small
      KernelRuns.text.module_t.same
      KernelRuns.text.module_t.small KernelRuns.text.fixed_px_f.length (by decide) kept_px_f_t cap
  · exact moved_free KernelRuns.text.moved_px_f.same KernelRuns.text.moved_px_f.small
      KernelRuns.text.conflict_px_f.length
      (by decide) moved_px_f_f cap
  · exact moved_bound KernelRuns.text.moved_px_f.same KernelRuns.text.moved_px_f.small moved_px_f_t cap
  · exact kept_case KernelRuns.text.kept_px_t.same KernelRuns.text.kept_px_t.small
      KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.fixed_px_t.length (by decide) kept_px_t_f cap
  · exact kept_case KernelRuns.text.kept_px_t.same KernelRuns.text.kept_px_t.small
      KernelRuns.text.module_t.same
      KernelRuns.text.module_t.small KernelRuns.text.fixed_px_t.length (by decide) kept_px_t_t cap
  · exact moved_free KernelRuns.text.moved_px_t.same KernelRuns.text.moved_px_t.small
      KernelRuns.text.conflict_px_t.length
      (by decide) moved_px_t_f cap
  · exact moved_bound KernelRuns.text.moved_px_t.same KernelRuns.text.moved_px_t.small moved_px_t_t cap
  · exact kept_case KernelRuns.text.kept_xp_f.same KernelRuns.text.kept_xp_f.small
      KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.fixed_xp_f.length (by decide) kept_xp_f_f cap
  · exact kept_case KernelRuns.text.kept_xp_f.same KernelRuns.text.kept_xp_f.small
      KernelRuns.text.module_t.same
      KernelRuns.text.module_t.small KernelRuns.text.fixed_xp_f.length (by decide) kept_xp_f_t cap
  · exact moved_free KernelRuns.text.moved_xp_f.same KernelRuns.text.moved_xp_f.small
      KernelRuns.text.conflict_xp_f.length
      (by decide) moved_xp_f_f cap
  · exact moved_bound KernelRuns.text.moved_xp_f.same KernelRuns.text.moved_xp_f.small moved_xp_f_t cap
  · exact kept_case KernelRuns.text.kept_xp_t.same KernelRuns.text.kept_xp_t.small
      KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.fixed_xp_t.length (by decide) kept_xp_t_f cap
  · exact kept_case KernelRuns.text.kept_xp_t.same KernelRuns.text.kept_xp_t.small
      KernelRuns.text.module_t.same
      KernelRuns.text.module_t.small KernelRuns.text.fixed_xp_t.length (by decide) kept_xp_t_t cap
  · exact moved_free KernelRuns.text.moved_xp_t.same KernelRuns.text.moved_xp_t.small
      KernelRuns.text.conflict_xp_t.length
      (by decide) moved_xp_t_f cap
  · exact moved_bound KernelRuns.text.moved_xp_t.same KernelRuns.text.moved_xp_t.small moved_xp_t_t cap

end RustM4.SourceRuns
