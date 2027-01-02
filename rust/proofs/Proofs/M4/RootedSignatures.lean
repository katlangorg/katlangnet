import Proofs.M4.RootlessSignature
import Proofs.M4.RootWork

/-! Isolate the universal signature work that still reaches a
rewritten program. The concrete lifting witness is independent
of both progress and the universal result. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

def LiftWitness : Prop :=
  (∃ t : RustM3.Units, ∃ out, t.val = RustM2.Encoding.units "Inc(x) = x + 1\nK = Inc + 0\n0" ∧
    katlang_kernel.run t = .ok out ∧ Required.Lift out.input)

def RootedSignatures : Prop :=
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
  ∀ d l a first original root staged,
    parser.parse t cap profile = .ok d → d.root ≠ none →
    acquire t d profile ops policy inputs = .ok l →
    with_modules t cap profile ops policy inputs = .ok a →
    EntryChecks l policy inputs →
    katlang_kernel.begin l = .ok (first,original,root) →
    resolve first root = .ok staged → a.selection = staged.selection →
    Applied.Reported first root staged → root = l.root →
    staged.rewrites.complete = true → SignatureAt staged

private theorem from_route (all : Completion.SignatureConstruction) : RootedSignatures := by
  intro t cap profile ops policy inputs fit within d l a first old root b
    read _ run _ _ start next _ _ _ active
  obtain ⟨_,_,_,_,_,_,_,get,take,entry,step,_,_,ready⟩ :=
    all.2 t cap profile ops policy inputs fit within
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans run)
  obtain ⟨rfl,same⟩ := Prod.mk.inj (Result.ok_injective (entry.symm.trans start))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  cases Result.ok_injective (step.symm.trans next)
  exact ready active

theorem signature_construction :
    Completion.SignatureConstruction ↔ LiftWitness ∧ Total ∧ RootedSignatures := by
  constructor
  · intro all
    refine ⟨all.1,regular.mpr ?_,from_route all⟩
    intro t cap profile ops policy inputs fit within
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,call,_⟩ := all.2 t cap profile ops policy inputs fit within
    exact ⟨_,call⟩
  rintro ⟨lifted,total,rooted⟩
  refine ⟨lifted,?_⟩
  intro t cap profile ops policy inputs fit within
  obtain ⟨a,call⟩ := total t cap profile ops policy inputs fit
  obtain ⟨d,l,x,old,root,b,read,run,first,step,sel,rwrt,_,_,_,_,_,done⟩ :=
    Applied.receipt call within
  by_cases nil : d.root = none
  · obtain ⟨_,_,got,last,_,_,_,_,start,next,chosen,result⟩ := Idle.signatures read nil fit within policy
    exact ⟨_,_,_,_,_,_,_,read,got,start,next,last,chosen,result⟩
  refine ⟨d,l,a,x,old,root,b,read,run,first,step,call,sel,?_⟩
  intro active
  have clear := checks read fit run call (by rw [rwrt]; exact active)
  obtain ⟨trace,same⟩ := done active
  exact rooted _ _ _ _ _ _ fit within d l a x old root b read nil run call clear
    first step sel trace same active

end RustM4.Configured
