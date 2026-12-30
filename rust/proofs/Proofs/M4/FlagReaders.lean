import Proofs.M4.FlagInspection

/-! Reader lists are allocated by the pair of region and name.
The index refers to a different list for each pair. A repeated
read adds a node to the existing list. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

abbrev Uses := Vec (Vec graph.Node)

def width (v : Vec graph.Node) := v.val.length

structure Readers (r : scope.Index Usize) (vs : Uses) : Prop where
  valid : Aligned r
  size : r.entries.val.length = vs.val.length
  inside : ∀ a b k, Entry r a b k → k.val < vs.val.length
  unique : ∀ a b c d k, Entry r a b k → Entry r c d k → a = c ∧ b = d

variable {r : scope.Index Usize} {vs : Uses} {a b : Usize}

theorem Readers.empty (new : scope.Index.new Usize = .ok r) :
    Readers r (alloc.vec.Vec.new _) := by
  obtain ⟨u,made,ok,nil,missing⟩ := Ownership.empty Usize
  have eq := Result.ok_injective (made.symm.trans new)
  subst u
  have no (x y z) (hit : Entry r x y z) : False := by
    cases (missing x y z).mpr hit
  exact ⟨ok,by rw [nil]; rfl,fun x y z hit => (no x y z hit).elim,
    fun x y _ _ z hit _ => (no x y z hit).elim⟩

theorem Readers.grow {u : scope.Index Usize} {xs : Uses} (prior : Readers r vs)
    (ok : Aligned u) (size : u.entries.val = r.entries.val ++ [alloc.vec.Vec.len vs])
    (rows : xs.val = vs.val ++ [alloc.vec.Vec.new _])
    (keys : ∀ i j z, Entry u i j z ↔
      Entry r i j z ∨ (i = a ∧ j = b ∧ z = alloc.vec.Vec.len vs)) :
    Readers u xs := by
  have fresh : (alloc.vec.Vec.len vs).val = vs.val.length := by simp
  refine ⟨ok,by simp [size,rows,prior.size],?_,?_⟩
  · intro i j z hit
    rw [rows,List.length_append,List.length_singleton]
    rcases (keys i j z).mp hit with old|⟨_,_,rfl⟩
    · exact Nat.lt_succ_of_lt (prior.inside _ _ _ old)
    rw [fresh]
    omega
  intro i j x y z left right
  rcases (keys i j z).mp left with l|⟨rfl,rfl,rfl⟩
  · rcases (keys x y z).mp right with h|⟨_,_,rfl⟩
    · exact prior.unique i j x y z l h
    have := prior.inside _ _ _ l
    omega
  rcases (keys x y _).mp right with h|⟨rfl,rfl,_⟩
  · have := prior.inside _ _ _ h
    omega
  exact ⟨rfl,rfl⟩

theorem Readers.prepare (prior : Readers r vs) (region word : Usize)
    (space : vs.val.length < Usize.max) :
    ∃ fresh u xs k,
      scope.Index.insert r region word (alloc.vec.Vec.len vs) = .ok (fresh,u) ∧
      (if fresh then alloc.vec.Vec.push vs (alloc.vec.Vec.new _) else Result.ok vs) = .ok xs ∧
      scope.Index.get u region word = .ok (some k) ∧
      Readers u xs ∧ k.val < xs.val.length ∧ xs.val.length ≤ vs.val.length + 1 ∧
      total width xs.val = total width vs.val := by
  obtain ⟨fresh,u,added,ok,miss,growth⟩ := insert prior.valid region word (alloc.vec.Vec.len vs)
    (by rw [prior.size]; exact space)
  obtain ⟨opt,read,exactKey⟩ := indexed ok region word
  cases fresh with
  | false =>
    change u = r at growth
    subst u
    have present : ∃ k, Entry r region word k := by
      by_contra absent
      cases miss.mpr absent
    obtain ⟨key,hit⟩ := present
    exact ⟨false,r,vs,key,added,rfl,read.trans (congrArg Result.ok ((exactKey key).mpr hit)),
      prior,prior.inside _ _ _ hit,Nat.le_succ _,rfl⟩
  | true =>
    simp only [↓reduceIte] at growth
    obtain ⟨entries,keys⟩ := growth
    obtain ⟨xs,push,eq⟩ := RustM2.push vs (alloc.vec.Vec.new _) space
    have valid := prior.grow ok entries eq keys
    have hit := (keys region word (alloc.vec.Vec.len vs)).mpr (.inr ⟨rfl,rfl,rfl⟩)
    exact ⟨true,u,xs,_,added,push,read.trans (congrArg Result.ok ((exactKey _).mpr hit)),
      valid,valid.inside _ _ _ hit,by simp [eq],by simp [eq,total,width]⟩

end RustM4.FixedMiss
