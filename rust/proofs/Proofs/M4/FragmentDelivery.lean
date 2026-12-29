import Proofs.M4.ForwardHandoff
import Proofs.M4.ConfiguredProgress

/-! Exact remainder of the old fragment obligation at the elaboration
boundary. A successful projection of the published graph forces the
root signature to be empty. Neither an execution result nor a separate
exposure gate is a prerequisite. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2

variable {t : Text} {a : Analysis} {id : graph.Instance}

theorem projected_head {w y} (check : projection.published a id w = .ok (.Ok y)) :
    ∃ b ps, a.program.bodies.val[id.val]? = some b ∧ b.pending = false ∧
      a.program.patterns.val[b.parameters.val]? = some ps ∧ ps.val = [] := by
  rw [projection.published] at check
  obtain ⟨b,body,check⟩ := returned check
  cases pending : b.pending with
  | true => simp [pending] at check
  | false =>
    simp only [pending,Bool.false_eq_true,↓reduceIte] at check
    obtain ⟨_,_,check⟩ := returned check
    obtain ⟨flag,_,check⟩ := returned check
    cases flag with
    | false => simp at check
    | true =>
      simp only [↓reduceIte] at check
      obtain ⟨xs,items,check⟩ := returned check
      obtain ⟨flag,empty,check⟩ := returned check
      cases flag with
      | false => simp at check
      | true =>
        cases get : a.program.patterns.val[b.parameters.val]? with
        | none => simp [graph.Graph.items,fetch,get] at items
        | some ps =>
          refine ⟨b,ps,(Admit.body_iff ..).mp body,pending,get,?_⟩
          simp [graph.Graph.items,fetch,get] at items
          subst xs
          simpa [core.slice.Slice.is_empty,Slice.length] using empty

theorem prepared_gate {program}
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted) (root : a.root = some id)
    (call : elaboration.elaborate t a id = .ok (.Ok program)) :
    a.exposure.rows = none ∧
      exposure.rows.Exposure.gate a.exposure a.program id = .ok .Ready := by
  rw [elaboration.elaborate] at call
  split at call
  · simp at call
  obtain ⟨raw,_,call⟩ := returned call
  cases raw with
  | Err => simp at call
  | Ok =>
    obtain ⟨result,check,call⟩ := returned call
    cases result with
    | Err => simp at call
    | Ok =>
      obtain ⟨_,_,body,_,params,empty⟩ := projected_head check
      exact Access.run_ready analysis accepted root body params (by rw [empty,Cardinality.empty])

theorem deliver_program {p program}
    (input : Input t p) (clean : issueFor p = none)
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted) (root : a.root = some id)
    (call : elaboration.elaborate t a id = .ok (.Ok program)) :
    ∃ r, katlang_kernel.run t = .ok ⟨a,some (.Ok r)⟩ ∧ Live t p.worksheet r := by
  obtain ⟨_,parse,image⟩ := RustM3.Fragment.preservation t p input
  cases Result.ok_injective ((Route.process analysis).1.symm.trans parse)
  obtain ⟨_,plan,ready⟩ := Front.checked t p input image clean
  cases core.result.Result.Ok.inj (plan.unique (Items.prepared call).2)
  obtain ⟨r,ran,live⟩ := RustM2.execution t p.worksheet _ ready
  have gate := (prepared_gate analysis accepted root call).2
  refine ⟨r,?_,live⟩
  rw [katlang_kernel.run,analysis,bind_ok,Route.on_approval _ _ accepted,root]
  simp [project_execution,gate,call,ran]

def Programs : Prop :=
  ∀ (t : Text) (p : Parsed), Input t p →
    ∃ a, analyze t lexer.MAX_NOTICES .Native = .ok a ∧
      (issueFor p = none → a.admission = some .Admitted ∧
        ∃ id program, a.root = some id ∧ elaboration.elaborate t a id = .ok (.Ok program))

theorem agreement : Completion.FragmentAgreement ↔ Programs := by
  constructor
  · intro all t p input
    obtain ⟨out,run,_,branch⟩ := all t p input
    have read := run
    rw [katlang_kernel.run] at read
    obtain ⟨a,analysis,delivered⟩ := returned read
    obtain ⟨same,_⟩ := Route.finish delivered
    refine ⟨out.input,by rw [same]; exact analysis,?_⟩
    intro clean
    rw [clean] at branch
    obtain ⟨accepted,r,report,_⟩ := branch
    obtain ⟨_,id,program,root,_,call,_⟩ := RustM3.result_from_graph t run report
    exact ⟨accepted,id,program,root,call⟩
  intro all t p input
  obtain ⟨a,analysis,get⟩ := all t p input
  cases issue : issueFor p with
  | some d =>
    obtain ⟨image,stop,run⟩ := run_diagnosed input issue analysis
    exact ⟨_,run,image,stop,rfl⟩
  | none =>
    obtain ⟨accepted,_,_,root,call⟩ := get issue
    obtain ⟨r,run,live⟩ := deliver_program input issue analysis accepted root call
    obtain ⟨_,parse,image⟩ := RustM3.Fragment.preservation t p input
    cases Result.ok_injective ((Route.process analysis).1.symm.trans parse)
    exact ⟨_,run,image,accepted,r,rfl,live⟩

end RustM4.Sheet
