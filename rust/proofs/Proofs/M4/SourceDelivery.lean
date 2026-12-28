import Proofs.M4.RootSource
import Proofs.M4.GateAdmission
import Proofs.M4.SavedGate

/-! What reaches the M2 projection if the source route publishes
row metadata. The M4 handoff deliberately stops at an input demand.
An admission refusal prevents even the projection request. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

theorem source_before {t cap profile ops policy inputs a v}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v)
    {r : exposure.rows.RowInputs} (saved : a.exposure.rows = some r) :
    ∃ id body, a.document.root = some id ∧ a.root = some id ∧
      a.program.bodies.val[id.val]? = some body ∧ Rows.Current r id body ∧
      exposure.rows.Exposure.gate a.exposure a.program id = .ok (.Before r.first) ∧
      project_execution t a id = .ok (.Err .Binding) ∧
      (v = .Admitted → deliver t a = .ok ⟨a,some (.Err .Binding)⟩) ∧
      (v ≠ .Admitted → deliver t a = .ok ⟨a,none⟩) := by
  obtain ⟨_,id,_,b,_,_,doc,_,_,ok,pub,root,current,_,derive,checked⟩ :=
    source_entry call verdict
  have full : a.exposure.complete = true := by
    obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ok root
    rw [same]
    exact ok.2.2.2.2.2.2
  obtain ⟨_,proof⟩ := derived derive full
  obtain ⟨_,_,_,_,_,_,_,rows,_⟩ := proof.actual
  obtain ⟨⟨body,stored,now⟩,before⟩ := Rows.saved_gate rows saved
  obtain ⟨_,shape,gate⟩ := admission_gate checked
  have actual := (gate a.exposure id).trans before
  have projection : project_execution t a id = .ok (.Err .Binding) := by
    simp [project_execution,actual]
  refine ⟨id,body,doc,current,?_,now,actual,projection,?_,?_⟩
  · rw [shape]
    exact stored
  · intro yes
    rw [Route.on_approval _ _ (verdict.trans (congrArg some yes)),current]
    simp only [projection,bind_ok]
  · intro no
    apply Route.no_admission
    exact fun agree => no (Option.some.inj (verdict.symm.trans agree))

theorem run_before {t a}
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted)
    {r : exposure.rows.RowInputs} (saved : a.exposure.rows = some r) :
    katlang_kernel.run t = .ok ⟨a,some (.Err .Binding)⟩ := by
  rw [katlang_kernel.run,analysis,bind_ok]
  unfold analyze at analysis
  obtain ⟨ops,_,analysis⟩ := returned analysis
  unfold katlang_kernel.process at analysis
  obtain ⟨policy,_,analysis⟩ := returned analysis
  unfold with_policy at analysis
  obtain ⟨_,_,_,_,_,_,_,_,stop,_⟩ := source_before analysis accepted saved
  exact stop rfl

end RustM4.Access
