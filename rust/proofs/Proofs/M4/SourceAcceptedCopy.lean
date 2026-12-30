import Proofs.M4.ActiveRequests
import Proofs.M4.SourceSurvivorOrder

/-! A selected module can assign a body number beyond the submitted
program. Only an old handle of a newly admitted selection needs the
survivor scan and the check against a copy. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

def CopyProgress (a ready : Analysis) (body : graph.Instance) (origin : Option graph.Site) : Prop :=
  ∀ changes host, admission.joining.submit a changes = .ok host → host.result = .Admitted →
    body < host.bodies →
      ∃ xs, SurvivorReads ready body xs ∧
        ∀ joined, Surviving ready.program xs joined →
          ∃ out, admission.joining.check_copy host.program host.compared joined body origin = .ok out

theorem joined_copy {a ready : Analysis} {body : graph.Instance} {origin : Option graph.Site}
    (admitted : ready.admission = some .Admitted)
    (step : CopyProgress a ready body origin)
    {changes host} (call : admission.joining.submit a changes = .ok host)
    (passed : host.result = .Admitted) :
    ∃ after, admission.joining.Submitted.join host ready body origin = .ok after := by
  simp only [admission.joining.Submitted.join,passed,bind_ok,uncurry_apply_pair,↓reduceIte]
  split
  · exact ⟨_,rfl⟩
  next outside =>
    obtain ⟨xs,scan,check⟩ := step changes host call passed (lt_of_not_ge outside)
    obtain ⟨joined,run,spec⟩ := survivor_order scan
    obtain ⟨⟨v,g,t⟩,done⟩ := check joined spec
    exact ⟨{host with program := g, result := v, compared := t},
      by simp [admitted,run,done]⟩

end RustM4.Clauses

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM3.Projection

/-- Production of the selected source and of evidence for the
copy comparison are independent of iterating the survivor index. -/
theorem arm_progress_of_copies
    (select : ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
      ¬Loading.Over t (some table) → ∀ a,
        with_modules t cap profile ops policy (some table) = .ok a →
        a.admission = some .Admitted → a.modules.published = true → Admissible a →
        ∀ body r, Clauses.EnteredArm a body r →
          ∃ b, materialization.select a r table = .ok b ∧
            (b.admission = some .Admitted → Clauses.CopyProgress a b body r.«import»)) :
    ArmProgress := by
  intro t cap profile ops policy table fit within a run passed published ready body r entered
  obtain ⟨b,call,copies⟩ :=
    select t cap profile ops policy table fit within a run passed published ready body r entered
  refine ⟨b,call,?_⟩
  intro given changes host submitted admitted
  exact Clauses.joined_copy given (copies given) submitted admitted

end RustM4.Configured
