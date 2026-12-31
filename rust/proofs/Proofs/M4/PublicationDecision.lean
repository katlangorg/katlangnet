import Proofs.M4.RootSource
import Proofs.M4.SourceAdmission

/-! Composition with the configured consumer. The calculation of eligibility
and the absence of an execution on refusal require no graph assumptions.
For an eager graph it remains to construct its storage facts at publication. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM3.Projection Completion

def Publishable (g : graph.Graph) (id : graph.Instance) : Prop :=
  g.nodes.val.length < Usize.max ∧
  ∀ ns : alloc.vec.Vec graph.Expression,
    ns.val = g.nodes.val ++ [⟨.Block id,none,none⟩] → Storage {g with nodes := ns}

theorem published {t cap profile ops policy inputs a}
    (run : with_modules t cap profile ops policy inputs = .ok a) :
    (a.admission.isSome = true ↔ Admissible a) ∧
    (a.admission ≠ some .Admitted → deliver t a = .ok ⟨a,none⟩) ∧
    ∀ v, a.admission = some v →
      ∃ id l b, a.root = some id ∧
        acquire t a.document profile ops policy inputs = .ok l ∧
        passes l = .ok b ∧ Eligible b ∧ b.root = some id ∧
        (Publishable b.program id → SourceDecision a.program id v ∧ RootTrace a.program id v) := by
  refine ⟨?_,Route.no_admission t a,?_⟩
  · by_cases over : Loading.Over t inputs
    · have early := Route.refused_root run over
      simp [early.stopped,Admissible,early.hidden]
    exact (Route.entry run over).2.2.2
  intro v verdict
  obtain ⟨_,id,l,b,_,_,_,load,actual,eligible,_,root,atRoot,_,_,called⟩ :=
    Access.source_entry run verdict
  refine ⟨id,l,b,atRoot,load,actual,eligible,root,?_⟩
  rintro ⟨room,stored⟩
  obtain ⟨_,_,result,choice⟩ := check_root b.program id room stored
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (result.symm.trans called))
  exact choice

end RustM4.SourceAdmission
