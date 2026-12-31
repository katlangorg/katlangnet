import Proofs.M4.SourceRunsChosen

/-! MOD-10: a conflict that no module can move away is reported before any request. -/

open Aeneas Aeneas.Std Result

copy_text kept_x_f := RustM4.Required.ambiguityText "x" false false
copy_text fixed_x_f := RustM4.Required.beforeAmbiguity "x" false
copy_text kept_x_t := RustM4.Required.ambiguityText "x" true false
copy_text fixed_x_t := RustM4.Required.beforeAmbiguity "x" true
copy_text kept_px_f := RustM4.Required.ambiguityText "~x" false false
copy_text fixed_px_f := RustM4.Required.beforeAmbiguity "~x" false
copy_text kept_px_t := RustM4.Required.ambiguityText "~x" true false
copy_text fixed_px_t := RustM4.Required.beforeAmbiguity "~x" true
copy_text kept_xp_f := RustM4.Required.ambiguityText "x~" false false
copy_text fixed_xp_f := RustM4.Required.beforeAmbiguity "x~" false
copy_text kept_xp_t := RustM4.Required.ambiguityText "x~" true false
copy_text fixed_xp_t := RustM4.Required.beforeAmbiguity "x~" true

namespace RustM4.SourceRuns

open katlang_kernel

theorem kept_x_f_f (c : Nat) : clashRun KernelRuns.text.kept_x_f KernelRuns.text.module_f
    KernelRuns.text.fixed_x_f.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_x_f_t (c : Nat) : clashRun KernelRuns.text.kept_x_f KernelRuns.text.module_t
    KernelRuns.text.fixed_x_f.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_x_t_f (c : Nat) : clashRun KernelRuns.text.kept_x_t KernelRuns.text.module_f
    KernelRuns.text.fixed_x_t.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_x_t_t (c : Nat) : clashRun KernelRuns.text.kept_x_t KernelRuns.text.module_t
    KernelRuns.text.fixed_x_t.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_px_f_f (c : Nat) : clashRun KernelRuns.text.kept_px_f KernelRuns.text.module_f
    KernelRuns.text.fixed_px_f.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_px_f_t (c : Nat) : clashRun KernelRuns.text.kept_px_f KernelRuns.text.module_t
    KernelRuns.text.fixed_px_f.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_px_t_f (c : Nat) : clashRun KernelRuns.text.kept_px_t KernelRuns.text.module_f
    KernelRuns.text.fixed_px_t.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_px_t_t (c : Nat) : clashRun KernelRuns.text.kept_px_t KernelRuns.text.module_t
    KernelRuns.text.fixed_px_t.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_xp_f_f (c : Nat) : clashRun KernelRuns.text.kept_xp_f KernelRuns.text.module_f
    KernelRuns.text.fixed_xp_f.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_xp_f_t (c : Nat) : clashRun KernelRuns.text.kept_xp_f KernelRuns.text.module_t
    KernelRuns.text.fixed_xp_f.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_xp_t_f (c : Nat) : clashRun KernelRuns.text.kept_xp_t KernelRuns.text.module_f
    KernelRuns.text.fixed_xp_t.size c := every (Q := clashRun _ _ _) (by by_running) c
theorem kept_xp_t_t (c : Nat) : clashRun KernelRuns.text.kept_xp_t KernelRuns.text.module_t
    KernelRuns.text.fixed_xp_t.size c := every (Q := clashRun _ _ _) (by by_running) c

theorem kept_case {row : String} {dot supplied : Bool} {l k : List Nat} {text : String}
    (hl : Spelled (Required.ambiguityText row dot false) l) (small : l.length ≤ 4294967295)
    (hk : Spelled text k) (sk : k.length ≤ 4294967295) {n : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeAmbiguity row dot)).length = n) (room : n + 3 ≤ 4294967295)
    (run : ∀ c, clashRun l k n c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ resource a,
      t.val = RustM2.Encoding.units (Required.ambiguityText row dot false) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat" text ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.AmbiguityTiming a cap.val row dot false ∧
      ∃ pending, a.modules.deferred.val = [pending] ∧
        (false = true → ∃ b,
          materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterAmbiguity b cap.val row dot supplied pending.body) := by
  obtain ⟨foo,hf,sf⟩ := submitted KernelRuns.text.name_foo.same (by decide)
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + 3) room
  obtain ⟨t,ops,table,resource,a,e1,e2,e3,e4,e5,e6,e7,pending,e8⟩ :=
    table_case hl small KernelRuns.text.address.same KernelRuns.text.address.small hk sk
      (t := Look.clashes start finish foo) (KernelRuns.Look.clashes.same _ _ hs _ _ he _ _ sf) cap (run cap.val)
      (P := fun a => Required.AmbiguityTiming a cap.val row dot false ∧
        ∃ pending, a.modules.deferred.val = [pending]) (by
      rintro a _ ⟨ds,es,ls,_,sum,h⟩
      simp only [Look.clashes,Look.bind_iff,Look.lone_iff,Look.massert_iff] at h
      obtain ⟨_,h1,_,h2,pending,h3,h4⟩ := h
      obtain ⟨a1,a2,a3,a4,a5,rfl⟩ := Look.idle_ok h1
      exact ⟨⟨a1,a2,a3,a4,h2,a5,Look.conflict_ok h4 hf sum (hs.trans hn.symm) (by rw [he,hn])⟩,pending,h3⟩)
  exact ⟨t,ops,table,resource,a,e1,e2,e3,e4,e5,e6,e7,pending,e8,fun h => nomatch h⟩

end RustM4.SourceRuns
