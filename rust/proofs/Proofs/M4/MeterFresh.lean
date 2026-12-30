import Proofs.M4.MeterGrowth

/-! A new open list is disjoint from all existing opens and all
pending targets. A body receives a separate empty bundle. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

variable {keys : List Nat}

theorem bundle (call : raw.Tree.bundle a = .ok (out,b)) : Spent a b 2 := by
  have move := (Blocks.bundle call).1
  rw [raw.Tree.bundle] at call
  obtain ⟨_,put,call⟩ := returned call
  cases Result.ok_injective call
  apply extension move rfl
  simp [footprint,cells,TablesUsed,Host.pushedAny put]
  omega

theorem pending (call : raw.Tree.bundle a = .ok (out,b)) :
    Pays a keys b (out.val :: keys) 2 := by
  intro valid
  obtain ⟨next,bill⟩ := bundle call keys valid
  obtain ⟨_,fresh,len,v,hit,blank⟩ := Blocks.bundle call
  have size : width b out.val = 0 := by simp [width,hit,blank]
  have unused : out.val ∉ keys := fun m =>
    Nat.not_lt_of_ge fresh.ge (valid.guarded.2.1 _ m)
  have old : b.bodies = a.bodies := by
    rw [raw.Tree.bundle] at call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  refine ⟨⟨next.ranked,List.nodup_cons.mpr ⟨unused,next.guarded.1⟩,?_,?_⟩,?_⟩
  · intro j h
    rcases List.mem_cons.mp h with rfl | m
    · omega
    exact next.guarded.2.1 _ m
  · intro scope mem
    refine ⟨(next.guarded.2.2 _ mem).1,fun h => ?_⟩
    rcases List.mem_cons.mp h with eq | used
    · rw [old] at mem
      have low := (valid.guarded.2.2 scope mem).1
      omega
    exact (next.guarded.2.2 _ mem).2 used
  rw [charge,size]
  simpa only [Nat.mul_zero,Nat.add_zero] using bill

theorem body {flag id} (call : raw.Tree.body a out flag = .ok (id,b)) : Spent a b 10 := by
  have move := (Blocks.body call).1
  rw [raw.Tree.body] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  rw [raw.Tree.bundle] at make
  obtain ⟨_,rows,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨_,put,call⟩ := returned call
  cases Result.ok_injective call
  apply extension move rfl
  simp [footprint,cells,TablesUsed,Host.pushedAny rows,Host.pushedAny put]
  omega

end RustM4.ParserRoom.Meter
