import Proofs.M4.RootlessReturn

/-! No parser root and no aggregate refusal. Return the actual
configured analysis, even on a syntax error or a stopped meter.
A published table does not grant admission in the absence of a
root. The unselected path has neither module requests nor effects. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage RustM3.Projection

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem rootless_completion (read : parser.parse t cap profile = .ok d)
    (nil : d.root = none) (fit : CallerTables.Fits ops inputs)
    (run : acquire t d profile ops policy inputs = .ok l) :
    ∃ z, complete l = .ok z ∧ z.document = d ∧ z.modules.requests.val = [] ∧
      z.modules.deferred.val = [] ∧ z.admission = none ∧
      (∀ u, katlang_kernel.deliver u z = .ok ⟨z,none⟩) ∧
      match Absent.initialFailure l.program policy with
      | none => Returned l policy z
      | some stop => Absent.Halted l none stop z := by
  obtain ⟨entry,again,idle⟩ := load read nil fit policy
  have same := Result.ok_injective (again.symm.trans run)
  subst entry
  cases decision : Absent.initialFailure l.program policy with
  | none =>
    obtain ⟨z,done,ok⟩ := finish_active read fit run idle decision
    exact ⟨z,done,ok.source.trans (Route.written run),ok.requests,ok.pending,ok.denied,ok.delivery,ok⟩
  | some stop =>
    obtain ⟨z,done,ok,_,requests,pending⟩ := stopped read fit run idle decision
    exact ⟨z,done,ok.written.trans (Route.written run),requests,pending,ok.idle,ok.deliver,ok⟩

theorem submission (read : parser.parse t cap profile = .ok d)
    (nil : d.root = none) (fit : CallerTables.Fits ops inputs)
    (within : ¬Loading.Over t inputs) (p : budget.Policy) :
    ∃ z, with_modules t cap profile ops p inputs = .ok z ∧
      RustM3.Spec RustM3.Grammar.language t cap profile z.document ∧
      z.modules.requests.val = [] ∧ z.modules.deferred.val = [] ∧ z.admission = none ∧
      katlang_kernel.deliver t z = .ok ⟨z,none⟩ ∧
      (∀ body table, materialization.requested z body = .ok none ∧
        Completion.SelectedBody z body table) := by
  obtain ⟨_,run,_⟩ := load read nil fit p
  obtain ⟨z,done,doc,no,empty,denied,out,_⟩ := rootless_completion read nil fit run
  have final : with_modules t cap profile ops p inputs = .ok z := by
    rw [Route.normal within,read,bind_ok,run,bind_ok,done]
  obtain ⟨_,again,spec⟩ := RustM3.source_parser t cap profile
  cases Result.ok_injective (again.symm.trans read)
  exact ⟨z,final,by rwa [doc],no,empty,denied,out t,no_requests fit final (by rwa [doc])⟩

end RustM4.Configured.Idle
