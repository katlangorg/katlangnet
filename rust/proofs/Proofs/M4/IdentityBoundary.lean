import Proofs.M4.IdentityBelow
import Proofs.M4.Threshold
import Proofs.M4.ProjectionCoverage

/-! The 4,097-unit input is outside the preserved fragment.
Its admission and readiness must be established separately on
its own analysis. A binding refusal cannot meet the length test. -/

namespace RustM4.IdentityInput

open Aeneas.Std katlang_kernel

def Above : Prop :=
  ∃ a id, analyze (text 4097 le_rfl) lexer.MAX_NOTICES .Native = .ok a ∧
    a.admission = some .Admitted ∧ a.root = some id ∧
    exposure.rows.Exposure.gate a.exposure a.program id = .ok .Ready

private theorem limit {t : RustM3.Units} {n : Nat} (large : 4096 < n)
    (len : t.val.length = n)
    (bytes : t.val = source ++ List.replicate (n - source.length) 32#u16) :
    (∃ u out, katlang_kernel.run u = .ok out ∧ Completion.PaddedIdentity n u out) ↔
      ∃ a id, analyze t lexer.MAX_NOTICES .Native = .ok a ∧
        a.admission = some .Admitted ∧ a.root = some id ∧
        exposure.rows.Exposure.gate a.exposure a.program id = .ok .Ready := by
  have long : 4096 < t.val.length := by omega
  constructor
  · rintro ⟨u,out,run,_,same,accepted,later⟩
    have eq : u = t := by apply Slice.ext; exact same.trans bytes.symm
    subst u
    rw [ite_eq_right (Nat.not_le.mpr large)] at later
    rcases Access.beyond run long with ⟨no,_⟩ | ⟨_,id,gate,root,step,answer⟩
    · exact (no accepted).elim
    rw [katlang_kernel.run] at run
    obtain ⟨a,analysis,delivery⟩ := returned run
    have current := (Route.finish delivery).1
    refine ⟨out.input,id,by rwa [current],accepted,root,?_⟩
    cases gate with
    | Ready => exact step
    | Whole | Before =>
      change out.execution = some (.Err .Binding) at answer
      rw [later] at answer
      cases answer
  rintro ⟨a,id,analysis,accepted,root,gate⟩
  have size : Slice.len t > 4096#usize := by simpa [UScalar.lt_equiv] using long
  refine ⟨t,⟨a,some (.Err .Length)⟩,?_,len,bytes,accepted,?_⟩
  · rw [katlang_kernel.run,analysis,bind_ok,Route.on_approval _ _ accepted,root]
    simp [project_execution,gate,elaboration.elaborate,size]
  rw [ite_eq_right (Nat.not_le.mpr large)]

theorem upper :
    (∃ t out, katlang_kernel.run t = .ok out ∧ Completion.PaddedIdentity 4097 t out) ↔
      Above := by
  obtain ⟨len,bytes⟩ := padded (n := 4097) (by decide) le_rfl
  exact limit (by decide) len bytes

theorem boundary (fragment : Completion.FragmentAgreement) :
    (∀ n ∈ [4095,4096,4097], ∃ t out, katlang_kernel.run t = .ok out ∧
      Completion.PaddedIdentity n t out) ↔ Above := by
  constructor
  · exact fun all => upper.mp (all 4097 (by simp))
  intro long n atN
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atN
  rcases atN with rfl | rfl | rfl
  · exact ⟨_,within fragment (by decide) (by decide) (by decide)⟩
  · exact ⟨_,within fragment (by decide) (by decide) (by decide)⟩
  exact upper.mpr long

end RustM4.IdentityInput
