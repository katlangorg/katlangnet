import Proofs.M4.RootlessHistory

/-! A missing parser root always blocks publication. A cancelled
or uninterrupted return needs no spare counter slot. An overlong
source has room even when a budget error follows the parser error. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel Reporting

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem report (read : parser.parse t cap profile = .ok d)
    (nil : d.root = none) (fit : CallerTables.Fits ops inputs)
    (within : ¬Loading.Over t inputs)
    (run : acquire t d profile ops policy inputs = .ok l)
    (space : ∀ stop, Absent.initialFailure l.program policy = some stop →
      stop ≠ .Cancelled → d.diagnostics.count.val < Usize.max) {early}
    (raw : RustM3.Retains d.diagnostics early (min cap.val 1000)) :
    ∃ z, with_modules t cap profile ops policy inputs = .ok z ∧
      RustM3.Retains z.document.diagnostics early (min cap.val 1000) ∧
      Summary z.reports early (limited z.meter.failure) (min cap.val 1000) ∧
      (∀ stop, z.meter.failure = some stop → stop ≠ .Cancelled →
        ∃ notice ∈ limited z.meter.failure, notice.reason = .StaticLimit) ∧
      z.document.diagnostics.errors.val > 0 ∧ Loading.Skipped z.modules true ∧
      z.modules.published = false ∧ z.admission = none := by
  obtain ⟨z,done,denied,initial,summary⟩ := counted read nil fit run space raw
  have final : with_modules t cap profile ops policy inputs = .ok z := by
    rw [Route.normal within,read,bind_ok,run,bind_ok,done]
  have entry := Route.entry final within
  cases Result.ok_injective (read.symm.trans entry.1)
  have bad : z.document.diagnostics.errors.val > 0 := by
    by_contra zero
    have := ParserRoom.clean_root entry.1 (by omega)
    simp [nil] at this
  have hidden : z.modules.published = false := Bool.eq_false_iff.mpr (fun pub =>
    (Nat.ne_of_gt bad) ((entry.2.2.1.mp pub).1))
  refine ⟨z,final,raw,summary,?_,bad,(Reporting.blocked final within raw bad).1,hidden,denied⟩
  intro stop failed visible
  have source : stop = .Source := by
    have result := initial.symm.trans failed
    unfold Absent.initialFailure rootStop at result
    split_ifs at result <;> cases result <;> first | rfl | exact (visible rfl).elim
  rw [failed,source]
  exact ⟨_,List.mem_singleton.mpr rfl,rfl⟩

theorem overlong_history (large : 2097152 < t.val.length)
    (fit : CallerTables.Fits ops inputs) (cap : Usize) (profile : reader.Profile)
    (policy : budget.Policy) :
    ∃ z, with_modules t cap profile ops policy inputs = .ok z ∧
      let early : List diagnostics.Diagnostic := [⟨.SourceLength (Slice.len t),none,.Error⟩]
      RustM3.Retains z.document.diagnostics early (min cap.val 1000) ∧
      Summary z.reports early (limited z.meter.failure) (min cap.val 1000) ∧
      (∀ stop, z.meter.failure = some stop → stop ≠ .Cancelled →
        ∃ notice ∈ limited z.meter.failure, notice.reason = .StaticLimit) ∧
      z.document.diagnostics.errors.val > 0 ∧ Loading.Skipped z.modules true ∧
      z.modules.published = false ∧ z.admission = none := by
  obtain ⟨d,get,root,_,_,_,_,raw,_⟩ := RustM3.source_limit t cap profile large
  obtain ⟨_,run,_⟩ := load get root fit policy
  have within : ¬Loading.Over t inputs := by
    rintro ⟨_,_,small,_⟩
    omega
  have room : d.diagnostics.count.val < Usize.max := by
    rw [raw.total,List.length_singleton]
    exact lt_of_lt_of_le (by decide) RustM3.Driver.platform
  exact report get root fit within run (fun _ _ _ => room) raw

end RustM4.Configured.Idle
