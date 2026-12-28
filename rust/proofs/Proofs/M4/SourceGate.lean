import Proofs.M4.RootSource
import Proofs.M4.GateAdmission
import Proofs.M4.RootObservation

namespace RustM4.Access

open Aeneas.Std katlang_kernel

/-- On the early gate path the row positions, binder order and network
come from this run. The two remaining semantic premises concern the
physical parents and the decoding of the program before admission. -/
theorem source_gate {t cap profile ops policy inputs a v}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v)
    {r : exposure.rows.RowInputs} (saved : a.exposure.rows = some r) :
    ∃ id g, a.document.root = some id ∧ a.root = some id ∧
      admission.check_root g id = .ok (v,a.program) ∧
      ∀ spell wired, Rows.Decodes a.exposure g id spell wired →
        Forest (physical g a.scopes) →
          exposure.rows.Exposure.gate a.exposure a.program id = .ok (.Before r.first) ∧
          RowEvidence g a.scopes a.facts a.map id a.exposure r spell wired := by
  obtain ⟨_,id,_,b,_,_,doc,_,_,ok,pub,root,current,head,derive,checked⟩ :=
    source_entry run verdict
  refine ⟨id,b.program,doc,current,checked,?_⟩
  intro spell wired decode forest
  have full : a.exposure.complete = true := by
    obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ok root
    rw [same]
    exact ok.2.2.2.2.2.2
  rw [(admission_gate checked).2.2]
  exact published_gate derive full saved decode head.toStarts forest

/-- All three root decisions, including an omitted table. A returned
source verdict determines the inspected body and its slot. For an
inferred root the report classifies the exact gate on that graph. -/
theorem source_rows {t cap profile ops policy inputs a v}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) :
    ∃ id g body, a.document.root = some id ∧ a.root = some id ∧
      admission.check_root g id = .ok (v,a.program) ∧ g.bodies.val[id.val]? = some body ∧
      (body.kind = .Inferred → ∀ spell wired, Rows.Decodes a.exposure g id spell wired →
        Forest (physical g a.scopes) →
          ∃ gate, exposure.rows.Exposure.gate a.exposure a.program id = .ok gate ∧
            GateReport g a.scopes a.facts a.map id a.exposure spell wired gate ∧
            Rows.Observation a.exposure spell wired gate) := by
  obtain ⟨_,id,_,b,_,_,doc,_,_,ok,pub,root,current,head,derive,checked⟩ :=
    source_entry run verdict
  have full : a.exposure.complete = true := by
    obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ok root
    rw [same]
    exact ok.2.2.2.2.2.2
  obtain ⟨_,proof⟩ := derived derive full
  obtain ⟨_,_,_,_,_,_,_,rows,_⟩ := proof.actual
  rw [exposure.rows.Flow.row_inputs] at rows
  obtain ⟨body,read,_⟩ := returned rows
  have stored := (Admit.body_iff ..).mp read
  refine ⟨id,b.program,body,doc,current,checked,stored,?_⟩
  intro inferred spell wired decode forest
  obtain ⟨gate,answer,report⟩ := published_rows derive full stored inferred decode head.toStarts forest
  exact ⟨gate,((admission_gate checked).2.2 _ _).trans answer,report,report.observation decode⟩

end RustM4.Access
