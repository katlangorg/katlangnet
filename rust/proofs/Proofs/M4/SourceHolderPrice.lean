import Proofs.M4.SourcePublishIndex
import Proofs.M4.SourceAliasHolders
import Proofs.M4.SourceHolderTurns

/-! The three generated holder loops have the same publications.
Count one possible publication per written row, even across a
change of container followed by a return to the same holder. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2 AliasTrace SourceScheduledRewriting

variable {m : overlay.Map} {g h k : graph.Graph} {id prev : graph.Instance}
  {it : Iter} {xs : List scope.Row} {a b : Nat}

theorem Publication.refl (g : graph.Graph) : Publication g g 0 :=
  ⟨List.prefix_refl _,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem Publication.trans (one : Publication g h a) (two : Publication h k b) :
    Publication g k (a + b) := by
  refine ⟨one.rows.trans two.rows,by rw [two.length,one.length,Nat.add_assoc],
    two.nodes.trans one.nodes,two.members.trans one.members,two.bodies.trans one.bodies,?_⟩
  intro zero
  obtain ⟨first,last⟩ := Nat.add_eq_zero_iff.mp zero
  exact (two.reuse last).trans (one.reuse first)

structure HolderCalls (it : Iter) (m : overlay.Map) (g : graph.Graph)
    (id prev : graph.Instance) (h : graph.Graph) : Prop where
  detect : overlay.Map.level_loop1 it m g id prev = .ok (h,id)
  absent : rewrite.Rewrites.body_loop0 it g m id prev = .ok h
  present : rewrite.Rewrites.body_loop2 it g m id prev = .ok h

private theorem next_calls {next : Iter} {row : scope.Row}
    (get : core.slice.iter.IteratorSliceIter.next it = .ok (some row,next))
    (step : (if row.container != id then
      if prev != row.container then overlay.Map.publish m g row.container else .ok g
      else .ok g) = .ok h)
    (later : HolderCalls next m h id row.container k) : HolderCalls it m g id prev k := by
  obtain ⟨det,absent,present⟩ := later
  constructor
  all_goals
    first
    | rw [overlay.Map.level_loop1.eq_def,get,bind_ok]
    | rw [rewrite.Rewrites.body_loop0.eq_def,get,bind_ok]
    | rw [rewrite.Rewrites.body_loop2.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    split at step
    next other =>
      rw [ite_eq_left other]
      split at step
      next different =>
        rwa [ite_eq_left different,step,bind_ok]
      next same =>
        rw [ite_eq_right same]
        cases Result.ok_injective step
        assumption
    next own =>
      rw [ite_eq_right own]
      cases Result.ok_injective step
      assumption

theorem source_holder_publications (pending : Rest it xs) (idx : RowIndex m g)
    (valid : ∀ row ∈ xs, row.container.val < g.bodies.val.length)
    (id prev : graph.Instance) (space : g.rows.val.length + 2 * turns id prev xs ≤ Usize.max) :
    ∃ h cost, HolderCalls it m g id prev h ∧ RowIndex m h ∧ Publication g h cost ∧
      cost ≤ 2 * turns id prev xs := by
  induction xs generalizing it g prev with
  | nil =>
    refine ⟨g,0,?_,idx,Publication.refl g,by simp [turns]⟩
    constructor
    · rw [overlay.Map.level_loop1.eq_def,exhausted pending,bind_ok]
      rfl
    · rw [rewrite.Rewrites.body_loop0.eq_def,exhausted pending,bind_ok]
      rfl
    · rw [rewrite.Rewrites.body_loop2.eq_def,exhausted pending,bind_ok]
      rfl
  | cons row tail ih =>
    obtain ⟨next,get,later⟩ := RustM2.more pending
    let bill := if row.container ≠ id ∧ prev ≠ row.container then 1 else 0
    have tally : turns id prev (row :: tail) = bill + turns id row.container tail := by simp only [turns,bill]
    rw [tally] at space
    obtain ⟨mid,a,step,ready,one,small⟩ : ∃ h cost,
        (if row.container != id then
          if prev != row.container then overlay.Map.publish m g row.container else .ok g
          else .ok g) = .ok h ∧ RowIndex m h ∧ Publication g h cost ∧ cost ≤ 2 * bill := by
      by_cases other : row.container != id
      · rw [ite_eq_left other]
        by_cases different : prev != row.container
        · rw [ite_eq_left different]
          have change : row.container ≠ id ∧ prev ≠ row.container := by simpa using And.intro other different
          have price : bill = 1 := ite_eq_left change
          rw [price,Nat.mul_one]
          exact source_publish_next idx (valid _ List.mem_cons_self) (by omega)
        rw [ite_eq_right different]
        exact ⟨g,0,rfl,idx,Publication.refl g,Nat.zero_le _⟩
      rw [ite_eq_right other]
      exact ⟨g,0,rfl,idx,Publication.refl g,Nat.zero_le _⟩
    have readable : ∀ r ∈ tail, r.container.val < mid.bodies.val.length := by
      rw [one.bodies]
      exact fun r hit => valid r (List.mem_cons_of_mem _ hit)
    have room : mid.rows.val.length + 2 * turns id row.container tail ≤ Usize.max := by rw [one.length]; omega
    obtain ⟨h,b,call,final,two,bound⟩ := ih later ready readable row.container room
    exact ⟨h,a+b,next_calls get step call,final,one.trans two,by rw [tally]; omega⟩

end RustM4.Configured.SourceGraphRoom
