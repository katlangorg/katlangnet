import Proofs.M4.PatternClaimReached

/-! Child addresses of the source tree, relative to the blank
prefix of one pattern list. Counting a shifted address recovers
the parser charge, regardless of the parse's final diagnostics. -/

namespace RustM4.ParserRoom.PatternSlots.Claims

open Aeneas.Std katlang_kernel
open Ownership (total)

def shifted (ps : List raw.Pattern) : List Nat :=
  ps.filterMap fun p => (inner p).map (fun i => 1 + i.val)

def descendants (tree : raw.Tree) := tree.patterns.val.flatMap fun ps => shifted ps.val

private theorem nodes (i : Nat) (ps : List raw.Pattern) :
    (shifted ps).count (1 + i) = total (fun p => fee i (inner p)) ps := by
  induction ps with
  | nil => simp [shifted,total]
  | cons p ps ih =>
    cases h : inner p with
    | none => simpa [shifted,total,h,fee] using ih
    | some j =>
      by_cases eq : i = j.val
      · simp [shifted,total,h,eq,fee] at ih ⊢
        omega
      simp [shifted,total,h,fee,eq,Ne.symm eq] at ih ⊢
      omega

theorem count (tree : raw.Tree) (i : Nat) :
    (descendants tree).count (1 + i) = total (nested i) tree.patterns.val := by
  unfold descendants
  generalize tree.patterns.val = ps
  induction ps with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.flatMap_cons,List.count_append,nodes,ih]
    simp [nested,total]

theorem blank (tree : raw.Tree) : 0 ∉ descendants tree := by
  intro seen
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp seen
  obtain ⟨p,_,get⟩ := List.mem_filterMap.mp hit
  obtain ⟨i,_,eq⟩ := Option.map_eq_some_iff.mp get
  omega

variable {tree : raw.Tree}

theorem Distinct.children (ok : Distinct tree) : (descendants tree).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro k
  cases k with
  | zero => simp [List.count_eq_zero_of_not_mem (blank tree)]
  | succ i =>
    have step := ok i
    unfold spent slots at step
    rw [Nat.add_comm i 1,count]
    split at step <;> omega

private theorem charge {α} (cost : α → Nat) {xs : List α} {x : α} (mem : x ∈ xs) :
    cost x ≤ total cost xs := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  simp [total]
  omega

theorem Distinct.head (ok : Distinct tree) {cs c} (group : cs ∈ tree.groups.val)
    (arm : c ∈ cs.branches.val) : 1 + c.parameters.val ∉ descendants tree := by
  intro seen
  let i := c.parameters.val
  have one : 1 ≤ heads i cs := by
    have := charge (fun a : raw.Clause => fee i (some a.parameters)) arm
    simpa [fee,i,heads] using this
  have both := one.trans (charge (heads i) group)
  have visited := List.count_pos_iff.mpr seen
  rw [count] at visited
  have step := ok i
  unfold spent slots at step
  unfold i at step both
  split at step <;> omega

end RustM4.ParserRoom.PatternSlots.Claims
