import Proofs.M4.SourceReady

/-! The length cutoff is reached only after the actual verdict and
root-input check. For inferred roots the read of the signature is
established by row construction, even when it stores no row table. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

theorem run_required {t a id}
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted) (atRoot : a.root = some id)
    {body : graph.Algorithm} {ps : Vec graph.Pattern}
    (stored : a.program.bodies.val[id.val]? = some body)
    (params : a.program.patterns.val[body.parameters.val]? = some ps)
    (needed : Cardinality.required ps.val = true) :
    katlang_kernel.run t = .ok ⟨a,some (.Err .Binding)⟩ := by
  cases saved : a.exposure.rows with
  | some _ => exact run_before analysis accepted saved
  | none =>
    have whole : exposure.rows.Exposure.gate a.exposure a.program id =
        .ok (.Whole body.parameters) := by
      simp [exposure.rows.Exposure.gate,saved,Rows.body stored,
        Cardinality.requires _ _ _ params,needed]
    rw [katlang_kernel.run,analysis,bind_ok,Route.on_approval _ _ accepted,atRoot]
    simp [project_execution,whole]

theorem stored_head {g : graph.Graph} {root : graph.Instance}
    {f : exposure.Flow} {result}
    (run : exposure.rows.Flow.row_inputs f g (some root) = .ok result) :
    ∃ b, g.bodies.val[root.val]? = some b ∧
      (b.kind = .Inferred → ∃ ps, g.patterns.val[b.parameters.val]? = some ps) := by
  unfold exposure.rows.Flow.row_inputs at run
  obtain ⟨b,read,run⟩ := returned run
  refine ⟨b,(Admit.body_iff ..).mp read,?_⟩
  intro inferred
  simp only [inferred,bind_ok,↓reduceIte] at run
  obtain ⟨_,check,_⟩ := returned run
  unfold signature.shapes.requires at check
  obtain ⟨_,get,_⟩ := returned check
  cases addr : g.patterns.val[b.parameters.val]? with
  | some v => exact ⟨v,rfl⟩
  | none => simp [graph.Graph.items,fetch,addr] at get

theorem native_head {t a v}
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (verdict : a.admission = some v) :
    ∃ id b, a.root = some id ∧ a.program.bodies.val[id.val]? = some b ∧
      (b.kind = .Inferred → ∃ ps, a.program.patterns.val[b.parameters.val]? = some ps) := by
  unfold analyze at analysis
  obtain ⟨_,_,analysis⟩ := returned analysis
  unfold katlang_kernel.process at analysis
  obtain ⟨_,_,analysis⟩ := returned analysis
  unfold with_policy at analysis
  obtain ⟨_,id,_,b,_,_,_,_,_,ok,pub,root,current,_,derive,checked⟩ :=
    source_entry analysis verdict
  have full : a.exposure.complete = true := by
    obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ok root
    rw [same]
    exact ok.2.2.2.2.2.2
  obtain ⟨_,proof⟩ := derived derive full
  obtain ⟨_,_,_,_,_,_,_,rows,_⟩ := proof.actual
  obtain ⟨_,shape,_⟩ := admission_gate checked
  refine ⟨id,?_⟩
  obtain ⟨body,atId,head⟩ := stored_head rows
  refine ⟨body,current,?_,?_⟩ <;> rw [shape]
  · exact atId
  · exact head

/-- Above the cutoff a native analysis still publishes its admission
decision. The first refusal determines whether execution is absent,
lacks a binding, or reaches the length check. -/
theorem run_cutoff {t a}
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (long : 4096 < t.val.length) :
    (a.admission ≠ some .Admitted → katlang_kernel.run t = .ok ⟨a,none⟩) ∧
    (a.admission = some .Admitted →
      ∃ id body, a.root = some id ∧ a.program.bodies.val[id.val]? = some body ∧
        (body.kind = .Inferred →
          ∃ ps, a.program.patterns.val[body.parameters.val]? = some ps ∧
            katlang_kernel.run t = .ok ⟨a,some (.Err
              (if Cardinality.required ps.val then .Binding else .Length))⟩)) := by
  constructor
  · intro blocked
    rw [katlang_kernel.run,analysis,bind_ok,Route.no_admission _ _ blocked]
  intro accepted
  obtain ⟨id,b,root,stored,head⟩ := native_head analysis accepted
  refine ⟨id,b,root,stored,?_⟩
  intro inferred
  obtain ⟨ps,params⟩ := head inferred
  refine ⟨ps,params,?_⟩
  cases needed : Cardinality.required ps.val
  · exact run_large analysis accepted root stored params needed long
  · exact run_required analysis accepted root stored params needed

end RustM4.Access
