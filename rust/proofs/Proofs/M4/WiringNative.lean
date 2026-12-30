import Proofs.M4.WiringEager

/-! A native body's pattern address is the slot returned by its
own registration. Both names of a Math operation address that
one body even after the first property has been installed. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

theorem Vector.parameter {xs ys word mode p}
    (prior : Vector 0 xs) (get : prelude.parameter word mode = .ok p)
    (push : alloc.vec.Vec.push xs p = .ok ys) : Vector 0 ys := by
  rw [prelude.parameter] at get
  cases Result.ok_injective get
  exact prior.add push trivial

theorem EagerStep.native {contract a b c}
    (call : prelude.signature g contract a b c = .ok (i,h)) : EagerStep g h ∧ i.val < h.bodies.val.length := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨v,_,asA⟩,first,call⟩ := returned call
  have one : EagerStep g v ∧ Vector 0 asA := by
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
  have two : EagerStep v w ∧ Vector 0 asB := by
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
  have three : EagerStep w z ∧ Vector 0 asC := by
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
  obtain ⟨step,inside⟩ := EagerStep.slot newBody (by intro _ _ _;exact nofun)
  obtain ⟨stored,good⟩ := EagerStep.signature list (flatC.later (Nat.zero_le _))
  have changed := EagerStep.revise edit {old with parameters := params} (fun h => h) rfl fun ok =>
    ⟨ok.parent,ok.head,good,ok.arms⟩
  have after := stored.trans changed
  exact ⟨((((one.trans two).trans three).trans step).trans after),inside.trans_le after.bodies⟩

theorem EagerStep.member {m word} (call : prelude.member g i word j = .ok (m,h))
    (ok : j.val < g.bodies.val.length) : EagerStep g h := by
  unfold prelude.member at call
  exact EagerStep.declared call ok

theorem EagerStep.register {word contract a b c m}
    (call : prelude.register g i word contract a b c = .ok (m,h)) : EagerStep g h := by
  rw [prelude.register] at call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  obtain ⟨change,inside⟩ := EagerStep.native add
  exact ((EagerStep.names g names).trans change).trans (EagerStep.member call inside)

theorem EagerStep.paired {full short a b}
    (call : prelude.math g i j full short a b = .ok h) : EagerStep g h := by
  rw [prelude.math] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,v⟩,make,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,z⟩,pub,call⟩ := returned call
  obtain ⟨⟨_,lower⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨made,inside⟩ := EagerStep.native make
  have one := EagerStep.member pub inside
  have first := (made.trans (.names v names)).trans one
  exact (first.trans (.names z lower)).trans (EagerStep.member plain (inside.trans_le one.bodies))

theorem Full.native {contract a b c}
    (call : prelude.signature g contract a b c = .ok (i,h)) : Full g h ∧ i.val < h.bodies.val.length :=
  let done := EagerStep.native call
  ⟨done.1.toFull,done.2⟩

theorem Full.member {m word} (call : prelude.member g i word j = .ok (m,h))
    (ok : j.val < g.bodies.val.length) : Full g h :=
  (EagerStep.member call ok).toFull

theorem Full.register {word contract a b c m}
    (call : prelude.register g i word contract a b c = .ok (m,h)) : Full g h :=
  (EagerStep.register call).toFull

theorem Full.paired {full short a b}
    (call : prelude.math g i j full short a b = .ok h) : Full g h :=
  (EagerStep.paired call).toFull

theorem native {contract a b c}
    (call : prelude.signature g contract a b c = .ok (i,h)) : Step g h ∧ i.val < h.bodies.val.length :=
  let done := Full.native call
  ⟨done.1.toStep,done.2⟩

theorem member {m word} (call : prelude.member g i word j = .ok (m,h))
    (ok : j.val < g.bodies.val.length) : Step g h :=
  (Full.member call ok).toStep

theorem register {word contract a b c m}
    (call : prelude.register g i word contract a b c = .ok (m,h)) : Step g h :=
  (Full.register call).toStep

theorem paired {full short a b}
    (call : prelude.math g i j full short a b = .ok h) : Step g h :=
  (Full.paired call).toStep

end RustM4.Configured.Absent.Wiring
