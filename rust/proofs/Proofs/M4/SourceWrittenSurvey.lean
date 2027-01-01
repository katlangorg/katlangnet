import Proofs.M4.SourceWrittenSurveyOrder
import Proofs.M4.SourceWrittenSurveyGates
import Proofs.M4.SourceWrittenSurveyGrowth
import Proofs.M4.SourceWrittenSurveyTurns
import Proofs.M4.SourceWrittenSurveyReplay
import Proofs.M4.SourceWrittenSurveySelection
import Proofs.M4.SourceWrittenSurveyVisit
import Proofs.M4.SourceWrittenSurveyPath
import Proofs.M4.SourceWrittenSurveyRows
import Proofs.M4.SourceWrittenSurveyClose
import Proofs.M4.SourceWrittenSurveyFrame
import Proofs.M4.SourceWrittenSurveyPositions
import Proofs.M4.SourceWrittenSurveyAnswers
import Proofs.M4.SourceWrittenSurveySteps
import Proofs.M4.SourceWrittenSurveyScan
import Proofs.M4.SourceWrittenSurveyKinds
import Proofs.M4.SourceWrittenSurveyLength
import Proofs.M4.SourceWrittenSurveyTransfer
import Proofs.M4.SourceWrittenSurveyUses
import Proofs.M4.SourceWrittenSurveyResult
import Proofs.M4.SourceWrittenSurveyFree
import Proofs.M4.SourceWrittenSurveyLower
import Proofs.M4.SourceWrittenSurveyLoaded
import Proofs.M4.SourceWrittenSurveyLine
import Proofs.M4.SourceWrittenSurveyToken
import Proofs.M4.SourceWrittenSurveyForest
import Proofs.M4.SourceWrittenSurveyCopy
import Proofs.M4.SourceWrittenSurveyDetector
import Proofs.M4.SourceWrittenSurveyDetection
import Proofs.M4.SourceWrittenSurveyRoots
import Proofs.M4.SourceWrittenSurveyAgreement

/-! The written-body survey on the graph returned by resolution.

`surveyed` follows the selection order, the actual writes and the
publication of the bodies. `coherent` follows the written forest through
detection to justify reading the final role even after another visit to
the same position. Both use the inputs supplied by the returned queries.

This statement is about returned values of the generated KatlangKernel
Lean model with its Aeneas library and external models. Correspondence
to the Rust source depends on rustc, Charon and Aeneas. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership SourceFinalSurvey

/-- The inputs of any successful query witness work for all written
and branch bodies, with the guards of the contract at each body. -/
theorem written {b : Analysis} (x : Run b) {spell : Spell} {m : Roles.Inputs}
    (inj : Function.Injective spell)
    (ask : Roles.Queries b.selection b.program (refs b) spell m) :
    Completion.WrittenSurvey b.selection b.program (refs b) m := by
  by_cases unique : b.facts.recovered.entries.val = []
  · exact (surveyed x inj ask unique).survey (coherent x m)
  intro _ _ _ _ _ _ _ _ _ empty
  exact (unique empty).elim

theorem source_written_survey : FromRoot (fun b =>
    ∀ spell : Spell, Function.Injective spell → ∃ m,
      Roles.Queries b.selection b.program (refs b) spell m ∧
      Completion.WrittenSurvey b.selection b.program (refs b) m) := by
  intro t cap profile ops policy inputs fit within d l a first original root staged
    read rooted load call entry start step chosen trace same active spell inj
  obtain ⟨x⟩ := source_root_run t cap profile ops policy inputs fit within d l a first original
    root staged read rooted load call entry start step chosen trace same active
  obtain ⟨p,r,s⟩ := x.bounds
  obtain ⟨m,ask⟩ := queries p r s spell
  exact ⟨m,ask,written x inj ask⟩

end RustM4.Configured.SourceWrittenSurvey
