import Proofs.M4.OrderTables

/-! The identity and duplicate projections share one encounter order.
The auxiliary tables are bounded by visits and completed frames. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

structure Tally (g : graph.Graph) (d : Network) (xs : List Part) (s : Order) : Prop where
  ids : Log g xs s.before s.repeated s.identities
  members : Names g xs s
  heads : Bounded s.heads xs.length
  shared : ∃ repeated, Tracked d s.shared repeated
  holds : Holds g d xs s

variable {g : graph.Graph} {d : Network} {xs : List Part} {s : Order} {p : Part}

theorem Tally.result (t : Tally g d xs s) : ResultOf g xs s :=
  ⟨t.ids.before,t.ids.collision,t.members.first⟩

theorem Tally.skip (t : Tally g d xs s) (blank : stored g p = none) (eq : written g p = none) :
    Tally g d (xs ++ [p]) s := by
  exact ⟨t.ids.skip eq,t.members.skip blank,t.heads.weaken (by simp),
    t.shared,t.holds.skip blank⟩

theorem initial (g : graph.Graph) (d : Network) :
    ∃ s, admission.order.Order.new = .ok s ∧ Tally g d [] s ∧ s.after.val.length = 0 ∧ (∀ q, ¬Marked s.shared q) := by
  obtain ⟨i,make,ok,len,blank⟩ := empty Unit
  obtain ⟨j,make',ok',len',blank'⟩ := empty graph.Member
  have none : Bounded i 0 := ⟨ok,by simp [len]⟩
  obtain ⟨j',start,tracked⟩ := first_marks d
  rw [make] at start
  cases Result.ok_injective start
  simp only [admission.order.Order.new,make,make',bind_ok]
  refine ⟨_,rfl,⟨⟨rfl,by simp [stamps],?_,none⟩,⟨ok',by simp [len',count],rfl,?_⟩,
    none,⟨[],tracked⟩,.start _ (fun n hit => nomatch (blank n 0#usize ()).mpr hit) rfl⟩,rfl,fun q => ?_⟩
  · intro key
    exact ⟨fun h => (nomatch (blank _ _ ()).mpr h),by simp [stamps]⟩
  · intro owner title id hit
    exact nomatch (blank' owner title id).mpr hit
  exact fun hit => nomatch (blank _ _ ()).mpr hit

end RustM4.Admit.Walk
