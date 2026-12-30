import Proofs.M4.FlagUnspent

/-! Account for the active stack and the reader lists still available
for forwarding with a single allowance. Only body marks require a
valid address in advance. Missing expression sites are skipped. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

def Addressed (g : graph.Graph) : Mark → Prop
  | .Body i => i.val < g.bodies.val.length
  | .Expression _ => True

structure Queue (g : graph.Graph) (c : Clause) (xs : List Mark) (used due : Nat) : Prop where
  readers : Readers c.readers c.uses
  sources : Aligned c.sources
  reached : Aligned c.reached
  count : c.reached.entries.val.length ≤ used
  stack : Stack c.work xs
  valid : ∀ x ∈ xs, Addressed g x
  bill : ∃ ids, Unspent c ids ∧ xs.length + total (price c) ids ≤ due

variable {g : graph.Graph} {c : Clause} {xs : List Mark} {x : Mark} {used due : Nat}

theorem queue_start (init : Seeded c g.nodes.val.length Usize.max) :
    ∃ xs, Queue g c xs 0 (2 * g.nodes.val.length) := by
  obtain ⟨ns,stack,bound⟩ := init.work
  refine ⟨ns.map Mark.Expression,init.readers,init.sources,init.reached,by simp [init.none],
    stack,?_,List.range c.uses.val.length,?_,?_⟩
  · intro x mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact trivial
  · intro a b k hit _
    exact List.mem_range.mpr (init.readers.inside a b k hit)
  rw [all_lists,List.length_map]
  have := init.uses
  omega

theorem Queue.more {n m} (q : Queue g c xs used due)
    (first : used ≤ n) (second : due ≤ m) : Queue g c xs n m := by
  obtain ⟨ids,ok,bill⟩ := q.bill
  exact ⟨q.readers,q.sources,q.reached,q.count.trans first,q.stack,q.valid,
    ids,ok,bill.trans second⟩

theorem Queue.pop (q : Queue g c (x::xs) used due) :
    ∃ p, walk.Pending.pop c.work = .ok (some x,p) ∧ Addressed g x ∧ 0 < due ∧
      Queue g {c with work := p} xs used (due-1) := by
  obtain ⟨p,run,ok⟩ := q.stack.pop
  obtain ⟨ids,valid,bill⟩ := q.bill
  rw [List.length_cons] at bill
  exact ⟨p,run,q.valid x (List.mem_cons_self ..),by omega,
    q.readers,q.sources,q.reached,q.count,ok,fun y mem => q.valid y (List.mem_cons_of_mem _ mem),
    ids,valid,show xs.length + total (price c) ids ≤ due-1 by omega⟩

theorem Queue.push (q : Queue g c xs used due) (room : due < Usize.max)
    (valid : Addressed g x) :
    ∃ p, walk.Pending.push c.work x = .ok p ∧
      Queue g {c with work := p} (x::xs) used (due+1) := by
  obtain ⟨ids,spare,bill⟩ := q.bill
  obtain ⟨p,put,stack⟩ := q.stack.push x (by omega)
  refine ⟨p,put,q.readers,q.sources,q.reached,q.count,stack,?_,ids,spare,?_⟩
  · intro y mem
    rcases List.mem_cons.mp mem with rfl | hit
    · exact valid
    exact q.valid y hit
  change (x::xs).length + total (price c) ids ≤ _
  rw [List.length_cons]
  omega

end RustM4.FixedMiss
