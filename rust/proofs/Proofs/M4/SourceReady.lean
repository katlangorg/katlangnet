import Proofs.M4.SourceDelivery

/-! A root whose stored signature accepts no supplied arguments needs
neither a saved row table nor a whole-root refusal. Establish readiness
before testing the execution length and without evaluating any row. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

theorem source_ready {t cap profile ops policy inputs a v id}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) (atRoot : a.root = some id)
    {body : graph.Algorithm} {ps : alloc.vec.Vec graph.Pattern}
    (stored : a.program.bodies.val[id.val]? = some body)
    (params : a.program.patterns.val[body.parameters.val]? = some ps)
    (zero : Cardinality.required ps.val = false) :
    a.exposure.rows = none ∧
    exposure.rows.Exposure.gate a.exposure a.program id = .ok .Ready := by
  obtain ⟨_,i,_,b,_,_,_,_,_,ok,pub,root,current,_,derive,checked⟩ :=
    source_entry call verdict
  cases Option.some.inj (current.symm.trans atRoot)
  have full : a.exposure.complete = true := by
    obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ok root
    rw [same]
    exact ok.2.2.2.2.2.2
  obtain ⟨_,proof⟩ := derived derive full
  obtain ⟨_,_,_,_,_,_,_,rows,_⟩ := proof.actual
  obtain ⟨_,shape,gate⟩ := admission_gate checked
  rw [shape] at stored params
  change b.program.bodies.val[id.val]? = some body at stored
  change b.program.patterns.val[body.parameters.val]? = some ps at params
  have clear := Cardinality.requires _ _ _ params
  rw [zero] at clear
  have absent : a.exposure.rows = none := by
    cases saved : a.exposure.rows with
    | none => rfl
    | some r =>
      rw [saved] at rows
      obtain ⟨alg,get,_,req⟩ := Rows.saved_head rows
      cases Option.some.inj (get.symm.trans stored)
      rw [clear] at req
      cases Result.ok_injective req
  exact ⟨absent,by rw [gate]; simp [exposure.rows.Exposure.gate,absent,Rows.body stored,clear]⟩

theorem capture_index {t a v}
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a) (verdict : a.admission = some v) :
    Ownership.Aligned a.scopes.captures := by
  unfold analyze at analysis
  obtain ⟨ops,_,analysis⟩ := returned analysis
  unfold katlang_kernel.process at analysis
  obtain ⟨policy,_,analysis⟩ := returned analysis
  unfold with_policy at analysis
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,entry,_⟩ := source_entry analysis verdict
  exact entry.index

theorem run_ready {t a id}
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted) (atRoot : a.root = some id)
    {body : graph.Algorithm} {ps : alloc.vec.Vec graph.Pattern}
    (stored : a.program.bodies.val[id.val]? = some body)
    (params : a.program.patterns.val[body.parameters.val]? = some ps)
    (zero : Cardinality.required ps.val = false) :
    a.exposure.rows = none ∧
    exposure.rows.Exposure.gate a.exposure a.program id = .ok .Ready := by
  unfold analyze at analysis
  obtain ⟨ops,_,analysis⟩ := returned analysis
  unfold katlang_kernel.process at analysis
  obtain ⟨policy,_,analysis⟩ := returned analysis
  unfold with_policy at analysis
  exact source_ready analysis accepted atRoot stored params zero

theorem run_large {t a id}
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted) (atRoot : a.root = some id)
    {body : graph.Algorithm} {ps : alloc.vec.Vec graph.Pattern}
    (stored : a.program.bodies.val[id.val]? = some body)
    (params : a.program.patterns.val[body.parameters.val]? = some ps)
    (zero : Cardinality.required ps.val = false) (long : 4096 < t.val.length) :
    katlang_kernel.run t = .ok ⟨a,some (.Err .Length)⟩ := by
  have ready := (run_ready analysis accepted atRoot stored params zero).2
  have size : Slice.len t > 4096#usize := by simpa [UScalar.lt_equiv] using long
  rw [katlang_kernel.run,analysis,bind_ok,Route.on_approval _ _ accepted,atRoot]
  simp [project_execution,ready,elaboration.elaborate,size]

end RustM4.Access
