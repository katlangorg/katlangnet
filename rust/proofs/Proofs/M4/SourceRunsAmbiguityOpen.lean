import Proofs.M4.SourceRunsChosen

/-! MOD-10: a conflict that the module can move away waits for the selection. -/

open Aeneas Aeneas.Std Result

copy_text moved_x_f := RustM4.Required.ambiguityText "x" false true
copy_text conflict_x_f := RustM4.Required.beforeAmbiguity "x" false
copy_text moved_x_t := RustM4.Required.ambiguityText "x" true true
copy_text conflict_x_t := RustM4.Required.beforeAmbiguity "x" true
copy_text moved_px_f := RustM4.Required.ambiguityText "~x" false true
copy_text conflict_px_f := RustM4.Required.beforeAmbiguity "~x" false
copy_text moved_px_t := RustM4.Required.ambiguityText "~x" true true
copy_text conflict_px_t := RustM4.Required.beforeAmbiguity "~x" true
copy_text moved_xp_f := RustM4.Required.ambiguityText "x~" false true
copy_text conflict_xp_f := RustM4.Required.beforeAmbiguity "x~" false
copy_text moved_xp_t := RustM4.Required.ambiguityText "x~" true true
copy_text conflict_xp_t := RustM4.Required.beforeAmbiguity "x~" true

namespace RustM4.SourceRuns

open katlang_kernel

theorem moved_x_f_f (c : Nat) : clashedRun KernelRuns.text.moved_x_f KernelRuns.text.module_f
    KernelRuns.text.conflict_x_f.size c := every (Q := clashedRun _ _ _) (by by_running) c
theorem moved_x_f_t (c : Nat) : settledRun KernelRuns.text.moved_x_f KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c
theorem moved_x_t_f (c : Nat) : clashedRun KernelRuns.text.moved_x_t KernelRuns.text.module_f
    KernelRuns.text.conflict_x_t.size c := every (Q := clashedRun _ _ _) (by by_running) c
theorem moved_x_t_t (c : Nat) : settledRun KernelRuns.text.moved_x_t KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c
theorem moved_px_f_f (c : Nat) : clashedRun KernelRuns.text.moved_px_f KernelRuns.text.module_f
    KernelRuns.text.conflict_px_f.size c := every (Q := clashedRun _ _ _) (by by_running) c
theorem moved_px_f_t (c : Nat) : settledRun KernelRuns.text.moved_px_f KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c
theorem moved_px_t_f (c : Nat) : clashedRun KernelRuns.text.moved_px_t KernelRuns.text.module_f
    KernelRuns.text.conflict_px_t.size c := every (Q := clashedRun _ _ _) (by by_running) c
theorem moved_px_t_t (c : Nat) : settledRun KernelRuns.text.moved_px_t KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c
theorem moved_xp_f_f (c : Nat) : clashedRun KernelRuns.text.moved_xp_f KernelRuns.text.module_f
    KernelRuns.text.conflict_xp_f.size c := every (Q := clashedRun _ _ _) (by by_running) c
theorem moved_xp_f_t (c : Nat) : settledRun KernelRuns.text.moved_xp_f KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c
theorem moved_xp_t_f (c : Nat) : clashedRun KernelRuns.text.moved_xp_t KernelRuns.text.module_f
    KernelRuns.text.conflict_xp_t.size c := every (Q := clashedRun _ _ _) (by by_running) c
theorem moved_xp_t_t (c : Nat) : settledRun KernelRuns.text.moved_xp_t KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c

theorem moved_bound {row : String} {dot : Bool} {l : List Nat}
    (hl : Spelled (Required.ambiguityText row dot true) l) (small : l.length ≤ 4294967295)
    (run : ∀ c, settledRun l KernelRuns.text.module_t c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ resource a,
      t.val = RustM2.Encoding.units (Required.ambiguityText row dot true) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat" "public k = 5" ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.AmbiguityTiming a cap.val row dot true ∧
      ∃ pending, a.modules.deferred.val = [pending] ∧
        (true = true → ∃ b,
          materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterAmbiguity b cap.val row dot true pending.body) := by
  obtain ⟨url,hu,su⟩ := submitted KernelRuns.text.address.same (by decide)
  refine chosen_case hl small KernelRuns.text.address.same KernelRuns.text.address.small
    KernelRuns.text.module_t.same KernelRuns.text.module_t.small KernelRuns.Look.waits.same
    (fun _ _ h => KernelRuns.Look.settled.same _ _ su _ _ h) cap (run cap.val)
    (P := fun a table => Required.AmbiguityTiming a cap.val row dot true ∧
        ∃ pending, a.modules.deferred.val = [pending] ∧
        (true = true → ∃ b, materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterAmbiguity b cap.val row dot true pending.body)) ?_
  rintro a id b _ table ⟨ds,es,ls,_,sum,h⟩ pick ⟨dt,et,lt,_,sum2,h2⟩
  obtain ⟨a1,a2,a3,a4,a5,rfl,a6,a7,rfl,pending,a8,rfl⟩ := Look.waits_ok h
  obtain ⟨⟨b1,n,b2,b3⟩,b4,rfl,rfl⟩ := Look.settled_ok h2 hu
  exact ⟨⟨a1,a2,a3,a4,a6,a7,a5,sum⟩,pending,a8,fun _ => ⟨b,pick,b1,n,b2,b3,b4,sum2⟩⟩

theorem moved_free {row : String} {dot : Bool} {l : List Nat}
    (hl : Spelled (Required.ambiguityText row dot true) l) (small : l.length ≤ 4294967295) {n : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeAmbiguity row dot)).length = n) (room : n + 3 ≤ 4294967295)
    (run : ∀ c, clashedRun l KernelRuns.text.module_f n c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ resource a,
      t.val = RustM2.Encoding.units (Required.ambiguityText row dot true) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat" "public Other = 5" ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.AmbiguityTiming a cap.val row dot true ∧
      ∃ pending, a.modules.deferred.val = [pending] ∧
        (true = true → ∃ b,
          materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterAmbiguity b cap.val row dot false pending.body) := by
  obtain ⟨url,hu,su⟩ := submitted KernelRuns.text.address.same (by decide)
  obtain ⟨foo,hf,sf⟩ := submitted KernelRuns.text.name_foo.same (by decide)
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + 3) room
  refine chosen_case hl small KernelRuns.text.address.same KernelRuns.text.address.small
    KernelRuns.text.module_f.same KernelRuns.text.module_f.small KernelRuns.Look.waits.same
    (fun _ _ h => KernelRuns.Look.clashed.same _ _ hs _ _ he _ _ su _ _ sf _ _ h) cap (run cap.val)
    (P := fun a table => Required.AmbiguityTiming a cap.val row dot true ∧
        ∃ pending, a.modules.deferred.val = [pending] ∧
        (true = true → ∃ b, materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterAmbiguity b cap.val row dot false pending.body)) ?_
  rintro a id b _ table ⟨ds,es,ls,_,sum,h⟩ pick ⟨dt,et,lt,_,sum2,h2⟩
  obtain ⟨a1,a2,a3,a4,a5,rfl,a6,a7,rfl,pending,a8,rfl⟩ := Look.waits_ok h
  simp only [Look.clashed,Look.bind_iff,Look.nil_iff] at h2
  obtain ⟨_,b1,_,rfl,b2⟩ := h2
  obtain ⟨c1,m,c2,c3⟩ := Look.picked_ok b1 hu
  exact ⟨⟨a1,a2,a3,a4,a6,a7,a5,sum⟩,pending,a8,fun _ => ⟨b,pick,c1,m,c2,c3,
    Look.conflict_ok b2 hf sum2 (hs.trans hn.symm) (by rw [he,hn])⟩⟩

end RustM4.SourceRuns
