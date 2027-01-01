import Proofs.M4.SourceChoosingClose
import Proofs.M4.SourceChoosingComposing
import Proofs.M4.SourceChoosingComparing

/-! A table keeps one value for each exact key. Its reads and its insertions
return, whatever the keys mean. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceScheduledSettlement SourceChoosing

/-- A table with at most `n` keys. `Q` relates each key to its value. -/
structure Filled {α : Type} (t : catalog.Table α) (Q : catalog.Key → α → Prop) (n : Nat) : Prop where
  keys : RustM3.Names.Indexed t.keys
  size : t.values.val.length = t.keys.keys.val.length
  few : t.values.val.length ≤ n
  all : ∀ (i : Nat) k x, t.keys.keys.val[i]? = some k → t.values.val[i]? = some x → Q k x

/-- The key is in the table. -/
def Has {α : Type} (t : catalog.Table α) (k : catalog.Key) : Prop := k ∈ t.keys.keys.val

variable {α : Type} {t : catalog.Table α} {P Q : catalog.Key → α → Prop} {n m : Nat}

theorem Filled.fresh (α : Type) (Q : catalog.Key → α → Prop) : catalog.Table.new α ⦃ t => Filled t Q 0 ⦄ := by
  have run : catalog.Table.new α = .ok ⟨RustM3.Names.blank,alloc.vec.Vec.new _⟩ := by
    simp [catalog.Table.new,catalog.Catalog.new,RustM3.Names.blank]
  exact returns run ⟨RustM3.Names.empty,rfl,by simp,by simp⟩

theorem Filled.mono (h : Filled t P n) (sub : ∀ k x, P k x → Q k x) (less : n ≤ m) : Filled t Q m :=
  ⟨h.keys,h.size,h.few.trans less,fun i k x a b => sub k x (h.all i k x a b)⟩

theorem Filled.found (h : Filled t Q n) (k : catalog.Key) :
    catalog.Table.get t k ⦃ o => (∀ x, o = some x → Q k x) ∧ (o = none ↔ ¬Has t k) ⦄ := by
  unfold catalog.Table.get
  obtain ⟨o,run,ok⟩ := RustM3.Names.find h.keys k
  rw [run,bind_ok]
  cases o with
  | none => exact returns rfl ⟨by simp,fun _ => ok,fun _ => rfl⟩
  | some i =>
    have here : t.keys.keys.val[i.val]? = some k := ok
    have d : (alloc.vec.Vec.deref t.values).val = t.values.val := Slice.from_val _ _
    dsimp only
    rw [fetch,d]
    refine returns rfl ⟨fun x hit => h.all i.val k x here hit,fun none' => ?_,fun no => absurd (List.mem_of_getElem? here) no⟩
    have low := (List.getElem?_eq_some_iff.mp here).1
    have := List.getElem?_eq_none_iff.mp none'
    have size := h.size
    omega

theorem Filled.noted (h : Filled t Q n) (k : catalog.Key) {x : α} (good : Q k x) (room : n < Usize.max) :
    catalog.Table.insert t k x ⦃ u => Filled u Q (n+1) ∧ Has u k ∧ ∀ k', Has t k' → Has u k' ⦄ := by
  unfold catalog.Table.insert
  obtain ⟨id,fresh,keys,run,ok,here,updated⟩ := RustM3.Names.intern h.keys k (by have := h.few; have := h.size; omega)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have few := h.few
  have size := h.size
  cases fresh
  · change keys = t.keys at updated
    subst updated
    simp only [Bool.false_eq_true,ite_false]
    exact returns rfl ⟨⟨ok,size,few.trans (Nat.le_succ n),h.all⟩,List.mem_of_getElem? here,fun _ h => h⟩
  · simp only [ite_true] at updated ⊢
    obtain ⟨v,push,eq⟩ := RustM2.push t.values x (lt_of_le_of_lt h.few room)
    rw [push,bind_ok]
    refine returns rfl ⟨⟨ok,?_,?_,?_⟩,List.mem_of_getElem? here,fun k' old => ?_⟩
    · rw [eq,updated.2.2]; simp [size]
    · rw [eq]; simp; omega
    · intro i k' y at' val
      have at' : keys.keys.val[i]? = some k' := at'
      rw [updated.2.2] at at'
      rw [eq] at val
      by_cases old : i < t.keys.keys.val.length
      · rw [List.getElem?_append_left old] at at'
        rw [List.getElem?_append_left (by omega)] at val
        exact h.all i k' y at' val
      · have last : i = t.keys.keys.val.length := by
          have := (List.getElem?_eq_some_iff.mp at').1
          rw [List.length_append,List.length_singleton] at this
          omega
        subst last
        simp at at'
        rw [← size] at val
        simp at val
        rw [← at',← val]
        exact good
    · change k' ∈ keys.keys.val
      rw [updated.2.2]
      exact List.mem_append_left _ old

end RustM4.Configured.SourceReplaying
