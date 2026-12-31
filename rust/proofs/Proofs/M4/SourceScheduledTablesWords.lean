import Proofs.M4.Frames
import Proofs.M4.HostWords
import Proofs.M4.PlacementCalls

/-! Every stored member keeps a name that the word table holds. A key
that was read before the declaration is carried as a lower bound on the
table, so later graph operations cannot lose it. The word index must be
valid, because a repeated spelling returns the entry it finds. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel Access.Placement.Pass Access.Root

section

variable {n m u : graph.Names}

structure Grown (n m : graph.Names) : Prop where
  index : Words.Indexed m
  size : n.words.val.length ≤ m.words.val.length

theorem Grown.refl (h : Words.Indexed n) : Grown n n := ⟨h,le_rfl⟩

theorem Grown.trans (one : Grown n m) (two : Grown m u) : Grown n u :=
  ⟨two.index,one.size.trans two.size⟩

private theorem inside {i : graph.Name} {w} (word : Words.Spells n i w) :
    i.val < n.words.val.length := by
  by_contra outside
  rw [Words.Spells,List.getElem?_eq_none (Nat.le_of_not_gt outside)] at word
  cases word

private theorem embedded (old : Words.Embeds n m) :
    n.words.val.length ≤ m.words.val.length := by
  rcases Nat.eq_zero_or_pos n.words.val.length with none | some
  · omega
  have low : n.words.val.length - 1 < n.words.val.length := by omega
  obtain ⟨i,at'⟩ := Lowering.address (low.trans_le n.words.property)
  have read : Words.Spells n i (Words.label n.words.val[n.words.val.length - 1]) := by
    simp [Words.Spells,at',low]
  have := inside (old i _ read)
  omega

private theorem kept {i : graph.Name} {w} (done : Words.Inserted n m i w) :
    Grown n m ∧ i.val < m.words.val.length :=
  ⟨⟨done.index,embedded done.old⟩,inside done.name⟩

-- A full table accepts no new spelling. A successful call found an old one.
private theorem full (h : Words.Indexed n) (no : ¬n.words.val.length < Usize.max) {k i fresh c}
    (run : catalog.Catalog.intern n.index k = .ok ((i,fresh),c)) :
    fresh = false ∧ c = n.index ∧ i.val < n.words.val.length := by
  obtain ⟨o,look,found⟩ := RustM3.Names.find h.valid k
  rw [catalog.Catalog.intern,look,bind_ok] at run
  cases o with
  | none =>
    obtain ⟨_,push,_⟩ := returned run
    have size := congrArg List.length (Host.pushedAny push)
    rw [List.length_append,List.length_singleton,h.size] at size
    rename_i v _
    have := v.property
    omega
  | some j =>
    obtain ⟨pair,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact ⟨rfl,rfl,by rw [←h.size]; exact (List.getElem?_eq_some_iff.mp found).choose⟩

theorem interned (h : Words.Indexed n) {s i} (run : graph.Names.intern n s = .ok (i,m)) :
    Grown n m ∧ i.val < m.words.val.length := by
  by_cases room : n.words.val.length < Usize.max
  · obtain ⟨_,_,same,done⟩ := Words.intern h room s
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (same.symm.trans run))
    exact kept done
  rw [graph.Names.intern] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨⟨_,_⟩,_⟩,add,run⟩ := returned run
  obtain ⟨rfl,rfl,low⟩ := full h room add
  cases Result.ok_injective run
  exact ⟨⟨h,le_rfl⟩,low⟩

theorem synthesized (h : Words.Indexed n) {unit serial holder i}
    (run : graph.Names.synthetic n unit serial holder = .ok (i,m)) :
    Grown n m ∧ i.val < m.words.val.length := by
  by_cases room : n.words.val.length < Usize.max
  · obtain ⟨_,_,same,done⟩ := Words.synthetic h room unit serial holder
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (same.symm.trans run))
    exact kept done
  rw [graph.Names.synthetic] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases holder <;>
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨⟨_,_⟩,_⟩,add,run⟩ := returned run
    obtain ⟨rfl,rfl,low⟩ := full h room add
    cases Result.ok_injective run
    exact ⟨⟨h,le_rfl⟩,low⟩

theorem spelled (h : Words.Indexed n) {s i} (run : graph.Names.ascii n s = .ok (i,m)) :
    Grown n m ∧ i.val < m.words.val.length := by
  rw [graph.Names.ascii] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact interned h run

theorem part {r : lower.Region} {s t i} (h : Words.Indexed n)
    (run : lower.Region.part r s t n = .ok (i,m)) :
    Grown n m ∧ i.val < m.words.val.length := by
  unfold lower.Region.part at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some => exact interned h run

end

end RustM4.Configured.SourceScheduledTables
