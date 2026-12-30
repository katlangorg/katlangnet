import Proofs.M4.FlagRegister

/-! The two parts of the seed scan have independent space bounds.
A site contributes at most one work item and one reader. A hoisted
assignment contributes at most one key per spliced output node. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

structure Seeded (c : Clause) (sites held : Nat) : Prop where
  readers : Readers c.readers c.uses
  lists : c.uses.val.length ≤ sites
  uses : total width c.uses.val ≤ sites
  sources : Aligned c.sources
  count : c.sources.entries.val.length ≤ held
  reached : Aligned c.reached
  none : c.reached.entries.val = []
  work : ∃ xs : List graph.Node, Stack c.work (xs.map Mark.Expression) ∧ xs.length ≤ sites

variable {c : Clause} {sites held : Nat}

theorem fresh_clause : ∃ c, Clause.new = .ok c ∧ Seeded c 0 0 := by
  obtain ⟨p,start,stack⟩ := Stack.fresh Mark
  obtain ⟨r,init,aligned,zero,_⟩ := Ownership.empty Usize
  obtain ⟨t,reached,valid,nil,_⟩ := Ownership.empty Unit
  simp only [Clause.new,start,init,reached,bind_ok]
  exact ⟨_,rfl,Readers.empty init,by simp,by simp [total],aligned,
    by simp [zero],valid,nil,[],stack,Nat.le_refl _⟩

theorem Seeded.more {m n} (s : Seeded c sites held) (left : sites ≤ m) (right : held ≤ n) :
    Seeded c m n := by
  obtain ⟨xs,stack,size⟩ := s.work
  exact ⟨s.readers,s.lists.trans left,s.uses.trans left,s.sources,s.count.trans right,
    s.reached,s.none,xs,stack,size.trans left⟩

theorem Seeded.register (s : Seeded c sites held) (room : sites < Usize.max)
    (region word n : Usize) :
    ∃ t, Clause.register c region word n = .ok t ∧ Seeded t (sites+1) held := by
  obtain ⟨t,run,ok,size,used,work,sources,reached⟩ :=
    s.readers.register region word n (s.lists.trans_lt room) (s.uses.trans_lt room)
  obtain ⟨xs,stack,bound⟩ := s.work
  refine ⟨t,run,ok,size.trans (Nat.add_le_add_right s.lists _),?_,by rw [sources]; exact s.sources,
    by rw [sources]; exact s.count,by rw [reached]; exact s.reached,
    by rw [reached]; exact s.none,xs,by rwa [work],bound.trans (Nat.le_succ _)⟩
  rw [used]
  exact Nat.add_le_add_right s.uses _

theorem Seeded.push (s : Seeded c sites held) (room : sites < Usize.max) (n : graph.Node) :
    ∃ p, walk.Pending.push c.work (.Expression n) = .ok p ∧
      Seeded {c with work := p} (sites+1) held := by
  obtain ⟨xs,stack,size⟩ := s.work
  obtain ⟨p,put,next⟩ := stack.push (.Expression n) (by simp; omega)
  exact ⟨p,put,s.readers,s.lists.trans (Nat.le_succ _),s.uses.trans (Nat.le_succ _),
    s.sources,s.count,s.reached,s.none,n::xs,next,Nat.succ_le_succ size⟩

theorem Seeded.store (s : Seeded c sites held) (room : held < Usize.max)
    (n : graph.Node) (word : graph.Name) :
    ∃ fresh t, scope.Index.insert c.sources n 0#usize word = .ok (fresh,t) ∧
      Seeded {c with sources := t} sites (held+1) := by
  obtain ⟨fresh,t,run,valid,_,eq⟩ := insert s.sources n 0#usize word (s.count.trans_lt room)
  refine ⟨fresh,t,run,s.readers,s.lists,s.uses,valid,?_,s.reached,s.none,s.work⟩
  change t.entries.val.length ≤ held+1
  split at eq
  · rw [eq.1,List.length_append,List.length_singleton]
    exact Nat.add_le_add_right s.count _
  rw [eq]
  exact s.count.trans (Nat.le_succ _)

end RustM4.FixedMiss
