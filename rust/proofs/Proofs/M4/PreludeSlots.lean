import Proofs.M4.SlotCount

/-! Successful prelude registrations append one body. Editing the
new signature and attaching the member cannot move an old body. -/

namespace RustM4.Lowering.PreludeSlots

open Aeneas.Std katlang_kernel SlotCount

variable {g u : graph.Graph} {i : graph.Instance}

private theorem builtin {k a b c} (run : prelude.signature g k a b c = .ok (i,u)) :
    u.bodies.val.length = g.bodies.val.length + 1 := by
  unfold prelude.signature at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨w,_,_⟩,first,run⟩ := returned run
  have one : w.bodies = g.bodies := by
    split at first
    · exact congrArg graph.Graph.bodies (Prod.mk.inj (Result.ok_injective first)).1.symm
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_⟩,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective first)
      rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,second,run⟩ := returned run
  have two : y.bodies = w.bodies := by
    split at second
    · exact congrArg graph.Graph.bodies (Prod.mk.inj (Result.ok_injective second)).1.symm
    · obtain ⟨⟨_,_⟩,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective second)
      rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨z,_⟩,third,run⟩ := returned run
  have three : z.bodies = y.bodies := by
    split at third
    · exact congrArg graph.Graph.bodies (Prod.mk.inj (Result.ok_injective third)).1.symm
    · obtain ⟨⟨_,_⟩,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective third)
      rfl
  obtain ⟨⟨_,h⟩,insert,run⟩ := returned run
  obtain ⟨⟨ps,j⟩,install,run⟩ := returned run
  have kept := SlotCount.signature install
  obtain ⟨⟨v,back⟩,change,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [update_count change,kept,(SlotCount.slot insert).2,three,two,one]

theorem registration {m owner spelling k a b c}
    (run : prelude.register g owner spelling k a b c = .ok (m,u)) :
    u.bodies.val.length = g.bodies.val.length + 1 := by
  unfold prelude.register at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,added,run⟩ := returned run
  unfold prelude.member at run
  rw [declaration run,builtin added]

end RustM4.Lowering.PreludeSlots
