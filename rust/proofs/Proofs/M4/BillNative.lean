import Proofs.M4.BillAfter

/-! The canonical Math name and its lower-case alias refer to
the same body. Both declarations are harmless for row splicing
because their shared destination still has the sentinel output. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel

variable {g h : graph.Graph} {i j : graph.Instance}

theorem Post.native {contract a b c}
    (call : prelude.signature g contract a b c = .ok (i,h)) :
    Post g h ∧ ¬Live h i.val := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨v,_,asA⟩,first,call⟩ := returned call
  have one : Post g v := by
    cases flag
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_⟩,_,first⟩ := returned first
      obtain ⟨_,get,first⟩ := returned first
      obtain ⟨_,push,first⟩ := returned first
      cases Result.ok_injective first
      exact .names _ _
    cases Result.ok_injective first
    exact .refl _
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨w,asB⟩,second,call⟩ := returned call
  have two : Post v w := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,second⟩ := returned second
      obtain ⟨_,get,second⟩ := returned second
      obtain ⟨_,push,second⟩ := returned second
      cases Result.ok_injective second
      exact .names _ _
    cases Result.ok_injective second
    exact .refl _
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨z,asC⟩,third,call⟩ := returned call
  have three : Post w z := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,third⟩ := returned third
      obtain ⟨_,get,third⟩ := returned third
      obtain ⟨_,push,third⟩ := returned third
      cases Result.ok_injective third
      exact .names _ _
    cases Result.ok_injective third
    exact .refl _
  obtain ⟨⟨_,_⟩,newBody,call⟩ := returned call
  obtain ⟨⟨params,_⟩,list,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨fresh,quiet⟩ := Post.slot newBody
  have base := ((one.trans two).trans three).trans fresh
  have last := (Post.signature list).trans
    (Post.keep edit {old with parameters := params} rfl rfl rfl)
  exact ⟨base.trans last,fun live => quiet (last.prior live)⟩

theorem Post.member {m word} (call : prelude.member g i word j = .ok (m,h))
    (quiet : ¬ Live g j.val) : Post g h := by
  unfold prelude.member at call
  exact Post.declared call quiet

theorem Post.register {word contract a b c m}
    (call : prelude.register g i word contract a b c = .ok (m,h)) : Post g h := by
  rw [prelude.register] at call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  obtain ⟨change,quiet⟩ := Post.native add
  exact ((Post.names g names).trans change).trans (Post.member call quiet)

theorem Post.paired {full short a b}
    (call : prelude.math g i j full short a b = .ok h) : Post g h := by
  rw [prelude.math] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,v⟩,make,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,z⟩,pub,call⟩ := returned call
  obtain ⟨⟨_,lower⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨made,quiet⟩ := Post.native make
  have one := Post.member pub quiet
  have first := (made.trans (.names v names)).trans one
  exact (first.trans (.names z lower)).trans
    (Post.member plain fun live => quiet (one.prior live))

end RustM4.Configured.Absent.Bill
