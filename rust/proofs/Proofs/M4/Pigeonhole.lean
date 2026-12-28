import Proofs.Primitives

/-! A duplicate-free list is no longer than a list that has a different
partner for each of its members. -/

namespace RustM4

theorem fits {α β : Type} {xs : List α} {ys : List β} (rel : α → β → Prop) (dup : xs.Nodup)
    (total : ∀ x ∈ xs, ∃ y ∈ ys, rel x y)
    (one : ∀ x ∈ xs, ∀ x' ∈ xs, ∀ y, rel x y → rel x' y → x = x') : xs.length ≤ ys.length := by
  have pick : ∀ x : {x // x ∈ xs}, ∃ y, y ∈ ys ∧ rel x.1 y := by
    intro x
    obtain ⟨y,mem,ok⟩ := total x.1 x.2
    exact ⟨y,mem,ok⟩
  choose f mem ok using pick
  have inj : Function.Injective f := by
    intro a b same
    exact Subtype.ext (one _ a.2 _ b.2 _ (ok a) (same ▸ ok b))
  have distinct : (xs.attach.map f).Nodup := (List.nodup_attach.mpr dup).map inj
  have sub : xs.attach.map f ⊆ ys := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact mem x
  simpa using distinct.length_le_of_subset sub

end RustM4
