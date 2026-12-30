import Proofs.M4.ForestSigns

/-! A native procedure can have an empty argument list. Either
way its parameters name a fresh root and no slot becomes a child. -/

namespace RustM4.Configured.Absent.Forest

open Aeneas.Std katlang_kernel
open Wiring (Vector)

variable {g h : graph.Graph} {i j : graph.Instance}

theorem Step.native {contract a b c}
    (call : prelude.signature g contract a b c = .ok (i,h)) : Step g h := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨v,_,asA⟩,first,call⟩ := returned call
  have one : Step g v ∧ Vector 0 asA := by
    cases flag
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_⟩,_,first⟩ := returned first
      obtain ⟨_,get,first⟩ := returned first
      obtain ⟨_,push,first⟩ := returned first
      cases Result.ok_injective first
      exact ⟨.names _ _,(Vector.empty 0).parameter get push⟩
    cases Result.ok_injective first
    exact ⟨.refl _,(Vector.empty 0)⟩
  obtain ⟨one,flatA⟩ := one
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨w,asB⟩,second,call⟩ := returned call
  have two : Step v w ∧ Vector 0 asB := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,second⟩ := returned second
      obtain ⟨_,get,second⟩ := returned second
      obtain ⟨_,push,second⟩ := returned second
      cases Result.ok_injective second
      exact ⟨.names _ _,flatA.parameter get push⟩
    cases Result.ok_injective second
    exact ⟨.refl _,flatA⟩
  obtain ⟨two,flatB⟩ := two
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨z,asC⟩,third,call⟩ := returned call
  have three : Step w z ∧ Vector 0 asC := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,third⟩ := returned third
      obtain ⟨_,get,third⟩ := returned third
      obtain ⟨_,push,third⟩ := returned third
      cases Result.ok_injective third
      exact ⟨.names _ _,flatB.parameter get push⟩
    cases Result.ok_injective third
    exact ⟨.refl _,flatB⟩
  obtain ⟨three,flatC⟩ := three
  obtain ⟨⟨_,_⟩,newBody,call⟩ := returned call
  obtain ⟨⟨params,_⟩,list,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have base := (((one.trans two).trans three).trans (Step.slot newBody))
  apply Step.under
  intro safe
  obtain ⟨stored,good⟩ := Step.signature list flatC (base.keeps safe)
  have changed := Step.revise edit {old with parameters := params} fun ok => ⟨good,ok.arms⟩
  exact (base.trans stored).trans changed

theorem Step.member {m word} (call : prelude.member g i word j = .ok (m,h)) : Step g h := by
  unfold prelude.member at call
  exact Step.declared call

theorem Step.register {word contract a b c m}
    (call : prelude.register g i word contract a b c = .ok (m,h)) : Step g h := by
  rw [prelude.register] at call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  have change := Step.native add
  exact ((Step.names g names).trans change).trans (Step.member call)

theorem Step.paired {full short a b}
    (call : prelude.math g i j full short a b = .ok h) : Step g h := by
  rw [prelude.math] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,v⟩,make,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,z⟩,pub,call⟩ := returned call
  obtain ⟨⟨_,lower⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  have made := Step.native make
  have one := Step.member pub
  have first := (made.trans (.names v names)).trans one
  exact (first.trans (.names z lower)).trans (Step.member plain)

end RustM4.Configured.Absent.Forest
