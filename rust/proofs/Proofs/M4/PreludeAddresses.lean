import Proofs.M4.PreludeSlots

/-! The two namespace identities are allocated after the source bodies.
Their positions do not depend on the host's list of operations. -/

namespace RustM4.Lowering.PreludeSlots

open Aeneas.Std katlang_kernel SlotCount

variable {g u : graph.Graph} {p : prelude.Prelude}

private def Retains (n : Nat) (r : Result graph.Graph) :=
  ∀ v, r = .ok v → n ≤ v.bodies.val.length

private theorem next {owner spelling k a b c n}
    {f : graph.Member × graph.Graph → Result graph.Graph} (before : n ≤ g.bodies.val.length)
    (after : ∀ m (w : graph.Graph), n ≤ w.bodies.val.length → Retains n (f (m,w))) :
    Retains n (Aeneas.Std.bind (prelude.register g owner spelling k a b c) f) := by
  intro v run
  obtain ⟨⟨m,w⟩,added,run⟩ := returned run
  exact after m w (by rw [registration added]; omega) v run

private theorem builtins {i} (run : prelude.builtins g i = .ok u) :
    g.bodies.val.length ≤ u.bodies.val.length := by
  suffices Retains g.bodies.val.length (prelude.builtins g i) from this u run
  simp only [prelude.builtins,lift,bind_ok]
  have prior : g.bodies.val.length ≤ g.bodies.val.length := Nat.le_refl _
  repeat
    refine next prior ?_
    intro _ _ prior
  intro v done
  cases Result.ok_injective done
  exact prior

theorem addresses {ops} (install : prelude.install g ops = .ok (p,u)) :
    p.owner.val = g.bodies.val.length ∧ p.owner.val < p.math.val := by
  simp only [prelude.install,lift,bind_ok] at install
  obtain ⟨⟨owner,v⟩,first,install⟩ := returned install
  obtain ⟨w,added,install⟩ := returned install
  obtain ⟨⟨_,h⟩,directive,install⟩ := returned install
  obtain ⟨⟨math,_⟩,second,install⟩ := returned install
  obtain ⟨⟨_,_⟩,_,install⟩ := returned install
  obtain ⟨⟨_,_⟩,_,install⟩ := returned install
  obtain ⟨_,_,install⟩ := returned install
  obtain ⟨_,_,install⟩ := returned install
  obtain ⟨_,_,install⟩ := returned install
  obtain ⟨⟨_,_⟩,_,install⟩ := returned install
  obtain ⟨⟨_,_⟩,_,install⟩ := returned install
  obtain ⟨⟨_,_⟩,_,install⟩ := returned install
  obtain ⟨⟨_,_⟩,_,install⟩ := returned install
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective install)
  refine ⟨(SlotCount.slot first).1,?_⟩
  change owner.val < math.val
  rw [(SlotCount.slot first).1,(SlotCount.slot second).1,registration directive]
  have := builtins added
  rw [(SlotCount.slot first).2] at this
  omega

end RustM4.Lowering.PreludeSlots
