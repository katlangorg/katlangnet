import Proofs.M4.IdleSignature
import Proofs.M4.RootlessSource

/-! Both initial meter outcomes. Use the actual selection and
the pre-publication graph, with the original quantification over
every injective spelling. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

def SignatureRoute (l : Loaded) (a : Analysis) : Prop :=
  ∃ first original root staged,
    katlang_kernel.begin l = .ok (first,original,root) ∧
    resolve first root = .ok staged ∧ a.selection = staged.selection ∧
    (staged.rewrites.complete = true → SignatureAt staged)

namespace Idle

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem signatures (read : parser.parse t cap profile = .ok d)
    (nil : d.root = none) (fit : CallerTables.Fits ops inputs)
    (within : ¬Loading.Over t inputs) (p : budget.Policy) :
    ∃ l a, acquire t d profile ops p inputs = .ok l ∧
      with_modules t cap profile ops p inputs = .ok a ∧ SignatureRoute l a := by
  obtain ⟨l,run,idle⟩ := load read nil fit p
  obtain ⟨z,done,_,_,_,_,_,result⟩ := rootless_completion read nil fit run
  have final : with_modules t cap profile ops p inputs = .ok z := by
    rw [Route.normal within,read,bind_ok,run,bind_ok,done]
  obtain ⟨_,_,a,orig,root,b,again,got,entry,step,chosen,applied,_⟩ := Applied.receipt final within
  cases Result.ok_injective (again.symm.trans read)
  cases Result.ok_injective (got.symm.trans run)
  refine ⟨l,z,run,final,a,orig,root,b,entry,step,chosen,?_⟩
  intro reached
  cases why : Absent.initialFailure l.program p with
  | some stop =>
    simp only [why] at result
    rw [←applied] at reached
    exact False.elim (Bool.false_ne_true (result.applied.symm.trans reached))
  | none =>
    obtain ⟨x,y,m,init,call,next,trace,_,_,_,_,_,scopes,_⟩ := resolve_rootless read fit run idle why
    have same := Result.ok_injective (entry.symm.trans call)
    obtain ⟨rfl,tail⟩ := Prod.mk.inj same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj tail
    cases Result.ok_injective (step.symm.trans next)
    exact signature_at read fit run idle why init call next trace scopes

end Idle
end RustM4.Configured
