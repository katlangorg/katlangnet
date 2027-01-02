import Proofs.M4.SourceHolderPrice
import Proofs.M4.SourceOccurrencePrice

/-! Accounting for returned publications. This direction needs no
invariant on the row index. A successful operation supplies its own
reads. The forward proof in SourceHolderPrice separately establishes
that each operation can run when the index is valid. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2 AliasTrace SourceScheduledRewriting
open Access.Root (appended)

variable {m : overlay.Map} {g h k : graph.Graph} {id prev : graph.Instance}
  {it : Iter} {xs : List scope.Row} {i j : graph.Rows}

private theorem bundle_return (call : overlay.Map.bundle m g i = .ok (j,h)) :
    ∃ amount, Publication g h amount ∧ h.bodies = g.bodies ∧ h.patterns = g.patterns ∧ amount ≤ 1 ∧
      (amount = 0 → j = i) := by
  unfold overlay.Map.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨flag,list⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · unfold graph.Graph.bundle at call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have rows := appended push
    exact ⟨1,⟨⟨[list],rows.symm⟩,by simp [rows],rfl,rfl,rfl,nofun⟩,rfl,rfl,le_rfl,nofun⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨0,Publication.refl _,rfl,rfl,Nat.zero_le _,fun _ => rfl⟩

/-- Neither the call nor the bound assumes that the initial graph is well
formed. In particular, the second bundle may read the first new row. -/
theorem source_publish_return (call : overlay.Map.publish m g id = .ok h) :
    ∃ amount, Publication g h amount ∧ amount ≤ 2 ∧ h.patterns = g.patterns := by
  unfold overlay.Map.publish at call
  obtain ⟨owner,read,call⟩ := returned call
  have found := (Admit.body_iff ..).mp read
  obtain ⟨⟨r,u⟩,first,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨q,v⟩,second,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨a,one,bodies1,p1,low,same⟩ := bundle_return first
  obtain ⟨b,two,bodies2,p2,high,also⟩ := bundle_return second
  have here : v.bodies.val[id.val]? = some owner := by rw [bodies2,bodies1,found]
  rw [Lowering.edit here,bind_ok,uncurry_apply_pair] at call
  cases Result.ok_injective call
  have all := one.trans two
  refine ⟨a+b,⟨all.rows,all.length,all.nodes,all.members,?_,?_⟩,by omega,p2.trans p1⟩
  · simp [Lowering.put,RustM3.write_val,bodies2,bodies1]
  intro zero
  obtain ⟨z,t⟩ := Nat.add_eq_zero_iff.mp zero
  rw [same z,also t,all.reuse zero]
  have put : RustM3.write g.bodies id owner = g.bodies := by
    apply alloc.vec.Vec.ext
    obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp found
    rw [RustM3.write_val,← eq,List.set_getElem_self]
  rw [Lowering.put,put]

/-- Every holder call in detection and both variants of rewriting. -/
theorem source_holder_return (pending : Rest it xs) (run : Holders it m g id prev h) :
    ∃ amount, Publication g h amount ∧ amount ≤ 2 * xs.length ∧ h.patterns = g.patterns := by
  induction xs generalizing it g prev with
  | nil =>
    cases run
    all_goals
      rename_i call
      first
      | rw [overlay.Map.level_loop1.eq_def,exhausted pending,bind_ok] at call
      | rw [rewrite.Rewrites.body_loop0.eq_def,exhausted pending,bind_ok] at call
      | rw [rewrite.Rewrites.body_loop2.eq_def,exhausted pending,bind_ok] at call
      cases Result.ok_injective call
      exact ⟨0,Publication.refl _,Nat.zero_le _,rfl⟩
  | cons row tail ih =>
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have finish {u a} (bill : Publication g u a) (limit : a ≤ 2) (same : u.patterns = g.patterns)
        (rest : Holders next m u id row.container h) :
        ∃ amount, Publication g h amount ∧ amount ≤ 2 * (row::tail).length ∧ h.patterns = g.patterns := by
      obtain ⟨b,more,bound,kept⟩ := ih later rest
      exact ⟨a+b,bill.trans more,by rw [List.length_cons]; omega,kept.trans same⟩
    cases run
    all_goals
      rename_i call
      first
      | rw [overlay.Map.level_loop1.eq_def,get,bind_ok] at call
      | rw [rewrite.Rewrites.body_loop0.eq_def,get,bind_ok] at call
      | rw [rewrite.Rewrites.body_loop2.eq_def,get,bind_ok] at call
      simp only [uncurry_apply_pair] at call
      split at call
      · split at call
        · obtain ⟨_,pub,call⟩ := returned call
          obtain ⟨_,paid,limit,kept⟩ := source_publish_return pub
          apply finish paid limit kept
          first | exact .detector call | exact .absent call | exact .present call
        apply finish (Publication.refl _) (by decide) rfl
        first | exact .detector call | exact .absent call | exact .present call
      apply finish (Publication.refl _) (by decide) rfl
      first | exact .detector call | exact .absent call | exact .present call

theorem source_level_return (pending : Rest it xs) (run : Holders it m g id id k)
    (owner : overlay.Map.publish m k id = .ok h) :
    ∃ amount, Publication g h amount ∧ amount ≤ 2 * (xs.length + 1) ∧
      extent h = extent g + amount ∧ h.patterns = g.patterns := by
  obtain ⟨a,first,low,p1⟩ := source_holder_return pending run
  obtain ⟨b,second,high,p2⟩ := source_publish_return owner
  have both := first.trans second
  exact ⟨a+b,both,by omega,by unfold extent; rw [both.nodes,both.length,Nat.add_assoc],p2.trans p1⟩

end RustM4.Configured.SourceGraphRoom
