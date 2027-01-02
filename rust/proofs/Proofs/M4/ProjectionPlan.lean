import Proofs.M4.RunPlan
import Proofs.M4.ProjectionPublished
import Proofs.M4.ProjectionBinding
import Proofs.M4.SourceCutoff

/-! Use the plan obtained from the parser at this precise input.
A graph refusal returns its own limit. A successful comparison
returns the very worksheet that the parser supplied, so the existing
application and execution proofs apply to the call made here. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

variable {t : Text} {a : Analysis} {id : graph.Instance}

theorem Reads.elaborate (h : Reads a) (atId : id.val < a.program.bodies.val.length)
    (read : parser.parse t lexer.MAX_NOTICES .Native = .ok a.document)
    (clean : a.document.diagnostics.errors.val = 0) (short : t.val.length ≤ 4096) :
    ∃ p, elaboration.elaborate t a id = .ok p := by
  obtain ⟨result,plan,_⟩ := prior read clean short
  obtain ⟨slot,bindAt⟩ := binding h.table atId
  have within : ¬ Slice.len t > 4096#usize := by simpa [UScalar.lt_equiv] using short
  simp only [elaboration.elaborate,within,↓reduceIte]
  cases plan with
  | outside get =>
    simp only [get,bind_ok]
    exact ⟨_,rfl⟩
  | @literal v get =>
    obtain ⟨answer,test⟩ := h.published atId (.Literal v)
    simp only [get,test,bind_ok]
    cases answer with
    | Err => exact ⟨_,rfl⟩
    | Ok value =>
      have same := Items.published test
      subst value
      simp only [bindAt,elaboration.agrees,bind_ok,↓reduceIte]
      exact ⟨_,rfl⟩
  | @call w _ get app =>
    obtain ⟨answer,test⟩ := h.published atId (.Application w)
    simp only [get,test,bind_ok]
    cases answer with
    | Err => exact ⟨_,rfl⟩
    | Ok value =>
      have same := Items.published test
      subst value
      simp only [app,bind_ok]
      cases result with
      | Err => exact ⟨_,rfl⟩
      | Ok proc =>
        obtain ⟨ok,agrees⟩ := agreement proc slot
        simp only [bindAt,agrees,bind_ok]
        cases ok <;> exact ⟨_,rfl⟩

theorem Reads.project (h : Reads a) (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted) (atRoot : a.root = some id) :
    ∃ r, project_execution t a id = .ok r := by
  obtain ⟨read,active⟩ := Route.process analysis
  have clean := (active.mp (by rw [accepted];rfl)).1.1
  obtain ⟨i,b,root,stored,_⟩ := Access.native_head analysis accepted
  cases Option.some.inj (root.symm.trans atRoot)
  have atId := (List.getElem?_eq_some_iff.mp stored).choose
  have atPs := (h.table.entries _ (List.mem_of_getElem? stored)).2.2.1
  obtain ⟨gate,get,_⟩ := Rows.gate a.exposure stored (List.getElem?_eq_getElem atPs)
  cases gate with
  | Ready => exact ready analysis accepted get (h.elaborate atId read clean)
  | Whole | Before => exact ⟨.Err .Binding,by simp [project_execution,get]⟩

end RustM4.DeliveryProof
