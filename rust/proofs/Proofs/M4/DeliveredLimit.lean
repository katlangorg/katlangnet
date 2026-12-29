import Proofs.RunCoverage
import Relations.M4.Completion

/-! All execution limits on the integrated entry. A failed gate returns
Binding. Once it opens, an invariant limit would have to survive the
historical projection on this very parse. The extra graph checks have
already been shown unable to introduce one. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

private theorem plan {t a id}
    (failed : elaboration.elaborate t a id = .ok (.Err .Invariant)) :
    t.val.length ≤ 4096 ∧ FragmentPlan t a.document (.Err .Invariant) := by
  rw [elaboration.elaborate] at failed
  split at failed
  · simp at failed
  next room =>
    refine ⟨by simpa [UScalar.lt_equiv] using room,?_⟩
    obtain ⟨first,read,failed⟩ := returned failed
    cases first with
    | Err =>
      cases Result.ok_injective failed
      exact .outside read
    | Ok w =>
      obtain ⟨second,check,failed⟩ := returned failed
      cases second with
      | Err =>
        cases Result.ok_injective failed
        exact (Items.published_limit check).elim
      | Ok v =>
        have equal := Items.published check
        subst v
        cases w with
        | Literal =>
          obtain ⟨_,_,failed⟩ := returned failed
          simp [elaboration.agrees] at failed
        | Application =>
          obtain ⟨program,app,failed⟩ := returned failed
          cases program with
          | Err =>
            cases Result.ok_injective failed
            exact .call read app
          | Ok =>
            obtain ⟨_,_,failed⟩ := returned failed
            obtain ⟨b,_,failed⟩ := returned failed
            cases b <;> simp at failed

theorem execution {t : Text} {a : Analysis} {id}
    (read : parser.parse t lexer.MAX_NOTICES .Native = .ok a.document)
    (clean : a.document.diagnostics.errors.val = 0) :
    project_execution t a id ≠ .ok (.Err .Invariant) := by
  intro failed
  obtain ⟨_,_,_,_,projected,safe,_⟩ := RustM3.run_coverage t
  apply safe
  apply Projected.unique projected
  rw [project_execution] at failed
  obtain ⟨gate,_,failed⟩ := returned failed
  cases gate <;> simp at failed
  obtain ⟨p,check,failed⟩ := returned failed
  cases p with
  | Err =>
    cases Result.ok_injective failed
    obtain ⟨size,step⟩ := plan check
    exact .outside read clean size step
  | Ok =>
    obtain ⟨size,step⟩ := Items.prepared check
    exact .ran read clean size step failed

/-- No assumption about the size, validity or contents of the submitted
slice. The result ranges over returns of the extracted public kernel. -/
theorem no_invariant {t : Text} {out} (run : katlang_kernel.run t = .ok out) :
    out.execution ≠ some (.Err .Invariant) := by
  rw [katlang_kernel.run] at run
  obtain ⟨a,analysis,result⟩ := returned run
  obtain ⟨read,gate⟩ := Route.process analysis
  by_cases admitted : a.admission = some .Admitted
  · have ready := gate.mp (by rw [admitted]; rfl)
    obtain ⟨id,root⟩ := Option.isSome_iff_exists.mp ready.2
    obtain ⟨_,action⟩ := Route.finish result
    rw [admitted,root] at action
    obtain ⟨r,ran,observed⟩ := action
    rw [observed]
    intro bad
    cases Option.some.inj bad
    exact execution read ready.1.1 ran
  rw [Route.no_admission _ _ admitted] at result
  cases Result.ok_injective result
  simp

/-- Exact remaining parts of the production obligation. The admitted case
still needs existence of the actual execution call. All other returns are
determined by the analyzer alone. All three boundary witnesses are retained. -/
theorem coverage :
    Completion.ProductionCoverage ↔
      (∀ t : Text, ∃ a, analyze t lexer.MAX_NOTICES .Native = .ok a ∧
        (a.admission = some .Admitted → ∀ id, a.root = some id →
          ∃ r, project_execution t a id = .ok r)) ∧
      ∀ n ∈ [4095,4096,4097], ∃ t out, katlang_kernel.run t = .ok out ∧
        Completion.PaddedIdentity n t out := by
  constructor
  · rintro ⟨all,edge⟩
    refine ⟨?_,edge⟩
    intro t
    obtain ⟨_,_,_,_,run,_⟩ := all t
    rw [katlang_kernel.run] at run
    obtain ⟨a,analysis,result⟩ := returned run
    refine ⟨a,analysis,?_⟩
    intro admitted id root
    obtain ⟨_,action⟩ := Route.finish result
    rw [admitted,root] at action
    obtain ⟨r,ran,_⟩ := action
    exact ⟨r,ran⟩
  rintro ⟨all,edge⟩
  refine ⟨?_,edge⟩
  intro t
  obtain ⟨a,analysis,ready⟩ := all t
  have delivered : ∃ out, deliver t a = .ok out := by
    by_cases admitted : a.admission = some .Admitted
    · obtain ⟨_,gate⟩ := Route.process analysis
      obtain ⟨id,root⟩ := Option.isSome_iff_exists.mp (gate.mp (by rw [admitted]; rfl)).2
      obtain ⟨r,ran⟩ := ready admitted id root
      exact ⟨⟨a,some r⟩,by simp [Route.on_approval _ _ admitted,root,ran]⟩
    exact ⟨_,Route.no_admission _ _ admitted⟩
  obtain ⟨out,result⟩ := delivered
  have run : katlang_kernel.run t = .ok out := by simp [katlang_kernel.run,analysis,result]
  obtain ⟨d,get,spec,seen⟩ := RustM3.source_execution t run
  exact ⟨d,out,get,spec,run,no_invariant run,seen⟩

end RustM4.DeliveryProof
