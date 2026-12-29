import Proofs.M4.DottedBuilder

/-! Composition keeps the order of the caller's requests and charges
all words and declarations in each group. -/

namespace RustM4.Host.Input.Dotted

open Aeneas.Std katlang_kernel

def Batch (ws : List Write) (n : Nat) : Prop :=
  ∃ qs, List.Forall₂ matchesWrite ws qs ∧ FitsKeys qs ∧ (qs.map charge).sum ≤ n

namespace Batch

variable {ws us : List Write} {w : Write} {c n : Nat}

theorem nil : Batch [] 0 := ⟨[],.nil,by simp [FitsKeys],by simp⟩

theorem cons (item : ItemFits w c) (tail : Batch ws n) : Batch (w :: ws) (c+n) := by
  obtain ⟨q,ok,room,cap⟩ := item
  obtain ⟨qs,pairs,keys,total⟩ := tail
  refine ⟨q::qs,.cons ok pairs,?_,?_⟩
  · intro j hit
    rcases List.mem_cons.mp hit with rfl|inside
    · exact room
    exact keys j inside
  rw [List.map_cons,List.sum_cons]
  exact Nat.add_le_add cap total

theorem single (item : ItemFits w c) : Batch [w] c := cons item nil

theorem append (first : Batch ws c) (second : Batch us n) : Batch (ws ++ us) (c+n) := by
  obtain ⟨qs,one,keys,cap⟩ := first
  obtain ⟨rs,two,other,total⟩ := second
  refine ⟨qs ++ rs,?_,?_,?_⟩
  · clear keys cap
    induction one with
    | nil => exact two
    | cons h _ ih => exact .cons h ih
  · intro j hit
    exact (List.mem_append.mp hit).elim (keys j) (other j)
  rw [List.map_append,List.sum_append]
  exact Nat.add_le_add cap total

theorem flat {f : Nat → List Write} (all : ∀ i < n, Batch (f i) c) :
    Batch ((List.range n).flatMap f) (n*c) := by
  induction n with
  | zero => simpa using nil
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.succ_mul]
    exact append (ih (fun i h => all i (by omega))) (all n (by omega))

theorem map {f : Nat → Write} (all : ∀ i < n, ItemFits (f i) c) :
    Batch ((List.range n).map f) (n*c) := by
  induction n with
  | zero => simpa using nil
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,Nat.succ_mul]
    exact append (ih (fun i h => all i (by omega))) (single (all n (by omega)))

end Batch

private theorem fixed :
    Batch [.word "M",.word "Z",.word "Q",.word "Inside",.literal,.rows,.user 1 1 [],
      .read 1,.alias 2 1] 14400 :=
  Batch.cons (word "M" (by decide)) <|
    Batch.cons (word "Z" (by decide)) <|
    Batch.cons (word "Q" (by decide)) <|
    Batch.cons (word "Inside" (by decide)) <|
    Batch.cons literal <|
    Batch.cons rows <|
    Batch.cons (user (n := 1600) (by decide) (by decide) (by simp [MemberRange])
      (by decide) (by decide)) <|
    Batch.cons (read_key (by decide)) <|
    Batch.single (alias_item (by decide) (by decide))

private theorem head_group {i : Nat} (cap : i < 7000) : Batch (heads i) 9600 :=
  Batch.cons (numbered "X" rfl cap) <|
    Batch.cons (read_key (by omega)) <|
    Batch.cons (read_key (by decide)) <|
    Batch.cons (dot (by omega) (by omega)) <|
    Batch.cons (numbered "A" rfl cap) <|
    Batch.single (alias_item (by omega) (by omega))

private theorem inside {count depth : Nat} (cap : count ≤ 7000) :
    Batch [.user (3 + count) 0 (((List.range count).map (fun i => (5 + 2*i, 2 + i))) ++
      (if depth = 0 then [] else [(1,0)]))] 7100 := by
  refine Batch.single (user (by omega) (by decide) ?_ ?_ (by decide))
  · intro x mem
    rcases List.mem_append.mp mem with left|right
    · obtain ⟨j,h,rfl⟩ := List.mem_map.mp left
      have := List.mem_range.mp h
      dsimp
      omega
    split at right
    · cases right
    simp only [List.mem_singleton] at right
    subst x
    decide
  split <;> simp <;> omega

private theorem outside {count uses child : Nat} (cap : count ≤ 7000) (wide : uses ≤ 7000)
    (bound : child < 8000) :
    Batch [.user (child + 2) 0 ([(1,0),(2,1)] ++
      (List.range uses).map (fun i => (Nat.add (4 + 2*count) i,child)))] 7100 := by
  refine Batch.single (user (by omega) (by decide) ?_ ?_ (by decide))
  · intro x mem
    rcases List.mem_append.mp mem with left|right
    · simp at left
      rcases left with rfl|rfl <;> decide
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp right
    have := List.mem_range.mp h
    change 4 + 2*count + j < 50000 ∧ child < 50000
    omega
  simp
  omega

theorem inputs {count depth uses : Nat} (block : Bool) (cap : count ≤ 7000)
    (high : depth ≤ 290) (wide : uses ≤ 7000) :
    ∃ qs, List.Forall₂ matchesWrite (requests count depth uses block) qs ∧ Room qs ∧ FitsKeys qs := by
  let levels := depth - 1
  let child := 2 + count + levels
  have bound : child < 8000 := by unfold child levels; omega
  have headsOk := Batch.flat (n := count) (f := heads) (c := 9600)
    (fun _ lt => head_group (by omega))
  have scopes := Batch.map (n := levels) (c := 1600)
    (f := fun i => .user (Nat.add (4 + count) i) 0 [(1,0),(3,Nat.add (2 + count) i)]) (by
      intro i lt
      refine user ?_ (by decide) ?_ (by simp) (by decide)
      · change 4 + count + i < 50000
        unfold levels at lt
        omega
      intro x mem
      simp at mem
      rcases mem with rfl|rfl
      · decide
      change 3 < 50000 ∧ 2 + count + i < 50000
      unfold levels at lt
      omega)
  have names := Batch.map (n := uses) (c := 1600) (f := fun i => .word ("H" ++ toString i))
    (fun i lt => numbered "H" rfl (by omega))
  have batch := (((((fixed.append headsOk).append (inside (depth := depth) cap)).append
    scopes).append names).append (outside cap wide bound))
  have finish {xs n} (b : Batch xs n) (le : n ≤ 80000000) :
      ∃ qs, List.Forall₂ matchesWrite xs qs ∧ Room qs ∧ FitsKeys qs := by
    obtain ⟨qs,pairs,keys,cost⟩ := b
    have := RustM3.Driver.platform
    exact ⟨qs,pairs,by unfold Room size; omega,keys⟩
  unfold requests
  cases block with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,List.append_nil]
    exact finish batch (by unfold levels; omega)
  | true =>
    exact finish (batch.append (Batch.single (Dotted.block (r := child+1) (by omega))))
      (by unfold levels; omega)

theorem start {count depth : Nat} (block : Bool) (cap : count ≤ 7000) (high : depth ≤ 290) :
    ∃ e, entry count depth block e := by
  have room := RustM2.room
  cases block with
  | true =>
    obtain ⟨k,eq⟩ := Lowering.address (i := 2 + 3*count) (by omega)
    exact ⟨.Expression k,rfl,eq⟩
  | false =>
    obtain ⟨k,eq⟩ := Lowering.address (i := 3 + count + (depth - 1)) (by omega)
    exact ⟨.Algorithm k,rfl,eq⟩

end RustM4.Host.Input.Dotted
