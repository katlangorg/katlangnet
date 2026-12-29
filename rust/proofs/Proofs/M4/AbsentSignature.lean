import Proofs.M4.AbsentEdit

/-! A native signature adds a body with empty opens and output.
Interning, marking the parameters with their coordinates and adding
a member leave expression storage unchanged. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

variable {h : graph.Graph} {i j : graph.Instance}

theorem native {contract a b c}
    (call : prelude.signature g contract a b c = .ok (i,h)) : Frame g h 3 := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨v,_,_⟩,first,call⟩ := returned call
  have one : Frame g v 0 := by
    cases flag
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_⟩,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      cases Result.ok_injective first
      exact .names _ _
    cases Result.ok_injective first
    exact .same rfl rfl rfl rfl
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨w,_⟩,second,call⟩ := returned call
  have two : Frame v w 0 := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      cases Result.ok_injective second
      exact .names _ _
    cases Result.ok_injective second
    exact .same rfl rfl rfl rfl
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨z,_⟩,third,call⟩ := returned call
  have three : Frame w z 0 := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      cases Result.ok_injective third
      exact .names _ _
    cases Result.ok_injective third
    exact .same rfl rfl rfl rfl
  obtain ⟨⟨_,_⟩,newBody,call⟩ := returned call
  obtain ⟨⟨params,_⟩,list,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have before := ((one.trans two).trans three).trans (fresh newBody)
  exact (before.trans (signature list)).trans (modify_body edit {old with parameters := params} rfl rfl)

theorem member {m word} (call : prelude.member g i word j = .ok (m,h)) : Frame g h 0 := by
  unfold prelude.member at call
  exact declared call

theorem register {word contract a b c m}
    (call : prelude.register g i word contract a b c = .ok (m,h)) : Frame g h 3 := by
  rw [prelude.register] at call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  exact ((Frame.names g names).trans (native add)).trans (member call)

theorem paired {full short a b}
    (call : prelude.math g i j full short a b = .ok h) : Frame g h 3 := by
  rw [prelude.math] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,v⟩,make,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,z⟩,pub,call⟩ := returned call
  obtain ⟨⟨_,lower⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  have first := ((native make).trans (.names v names)).trans (member pub)
  exact (first.trans (.names z lower)).trans (member plain)

end RustM4.Configured.Absent
