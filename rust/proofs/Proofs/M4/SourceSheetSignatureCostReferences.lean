import Proofs.M4.SourceSheetSignatureCostRoles

/-! A role walk cannot create an equation read. The same row invariant
applies to the initial survey and to the final pass over closed bodies. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open signature.equations
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.SourceSealing.Runs (Leaves Metered)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {p : overlay.Map}
  {c d : signature.Selection} {m t : budget.Meter} {i : graph.Instance}

private theorem rowsLoop (f : «structure».Facts) (rows : Rows g s p) (hit : i ∈ s.order.val) :
    ∀ c m v j, Safe g c → Returns (fun u => Safe g u.1 ∧ Same c u.1 ∧ u.2.1 = m)
      (Selection.references_loop0 c g s f p i m v j) := by
  apply Selection.references_loop0.fixpoint_induct g s f p i
    (motive := fun loop => ∀ c m v j, Safe g c →
      Returns (fun u => Safe g u.1 ∧ Same c u.1 ∧ u.2.1 = m) (loop c m v j))
  · frame_admissible
  intro loop ih c m v j prior u run
  obtain ⟨l,get,run⟩ := returned run
  obtain ⟨o,at_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨prior,.refl _,rfl⟩
  | some row =>
    rw [fetch,deref_val] at at_
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨q,read,run⟩ := returned run
    obtain ⟨r,_,run⟩ := returned run
    obtain ⟨⟨d,w,t⟩,call,run⟩ := returned run
    have term := rows i hit l get row (List.mem_of_getElem? (Result.ok_injective at_)) q read r
    obtain ⟨safe,same,clock⟩ := walk term prior call
    obtain ⟨last,eq,time⟩ := ih _ _ _ _ safe u run
    exact ⟨last,same.trans eq,time.trans clock⟩

/-- Case split on the actual signature lookup. Even a known target
contributes no edge because the only possible callee has callable role.
With no callee the lookup itself is skipped. -/
private theorem record {k n known z next} (safe : Safe g c)
    (run : System.record c.system k n known = .ok (z,next)) : z = c.system := by
  unfold signature.equations.System.record at run
  obtain ⟨u,read,run⟩ := returned run
  rw [signature.System.usage,fetch,bind_ok] at read
  cases here : c.system.uses.val[n.val]? with
  | none => simp [here] at read
  | some a =>
    simp only [deref_val,here] at read
    cases Result.ok_injective read
    rcases safe n _ here with no|⟨role,_⟩
    · rw [no] at run
      cases Result.ok_injective run
      rfl
    rw [role] at run
    cases h : u.callee with
    | none => rw [h] at run; cases Result.ok_injective run; rfl
    | some j =>
      rw [h] at run
      obtain ⟨x,_,run⟩ := returned run
      cases x <;> cases Result.ok_injective run <;> rfl

private theorem records {it xs k known z} (safe : Safe g c) (rest : Rest it xs)
    (run : Selection.references_loop1 it c.system k known = .ok z) : z = c.system := by
  induction xs generalizing it known with
  | nil =>
    rw [Selection.references_loop1,exhausted rest,bind_ok] at run
    exact (Result.ok_injective run).symm
  | cons n xs ih =>
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    rw [Selection.references_loop1,get,bind_ok] at run
    obtain ⟨⟨w,_⟩,go,run⟩ := returned run
    have eq := record safe go
    subst w
    exact ih tail run

theorem references (rows : Rows g s p) (hit : i ∈ s.order.val) (prior : Safe g c)
    (run : Selection.references c g s f p i m = .ok (d,t)) : Safe g d ∧ Same c d ∧ t = m := by
  unfold signature.equations.Selection.references at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact ⟨prior,.refl _,rfl⟩
  obtain ⟨⟨a,u,v⟩,go,run⟩ := returned run
  obtain ⟨safe,eq,time⟩ := rowsLoop f rows hit _ _ _ _ prior _ go
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨x,_⟩,_,run⟩ := returned run
    cases x <;> cases Result.ok_injective run <;>
      exact ⟨safe,⟨eq.equations,eq.earlier,eq.order,eq.plans,eq.answers⟩,time⟩
  | some k =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,iter,run⟩ := returned run
    rw [core.slice.Slice.iter] at iter
    cases Result.ok_injective iter
    obtain ⟨z,call,run⟩ := returned run
    have same := records safe (rest_start _) call
    subst z
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨x,_⟩,_,run⟩ := returned run
    cases x <;> cases Result.ok_injective run <;>
      exact ⟨safe,⟨eq.equations,eq.earlier,eq.order,eq.plans,eq.answers⟩,time⟩

private def clock : Metered → budget.Meter
  | (_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,m) => m

private theorem closeLoop (f : «structure».Facts) (rows : Rows g s p) :
    ∀ c m j, Safe g c → c.system.order.val = s.order.val →
      Returns (fun u => Same c (Leaves.last u) ∧ clock u = m)
        (Selection.close_loop c g s f p m j) := by
  apply Selection.close_loop.fixpoint_induct g s f p
    (motive := fun loop => ∀ c m j, Safe g c → c.system.order.val = s.order.val →
      Returns (fun u => Same c (Leaves.last u) ∧ clock u = m) (loop c m j))
  · frame_admissible
  intro loop ih c m j prior order u run
  obtain ⟨o,get,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨.refl _,rfl⟩
  | some i =>
    rw [fetch,deref_val,order] at get
    have mem := List.mem_of_getElem? (Result.ok_injective get)
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨d,t⟩,step,run⟩ := returned run
    have facts : Safe g d ∧ Same c d ∧ t = m := by
      split at step
      · obtain ⟨_,_,step⟩ := returned step
        obtain ⟨_,_,step⟩ := returned step
        split at step
        · cases Result.ok_injective step; exact ⟨prior,.refl _,rfl⟩
        dsimp only at step
        split at step
        · exact references rows mem prior step
        cases Result.ok_injective step; exact ⟨prior,.refl _,rfl⟩
      cases Result.ok_injective step; exact ⟨prior,.refl _,rfl⟩
    obtain ⟨safe,same,time⟩ := facts
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨eq,last⟩ := ih d t _ safe (by rw [same.order,order]) u run
    exact ⟨same.trans eq,last.trans time⟩

theorem close (rows : Rows g s p) (prior : Safe g c) (order : c.system.order.val = s.order.val)
    (run : Selection.close c g s f p m = .ok (d,t)) : Same c d ∧ t = m := by
  unfold signature.equations.Selection.close at run
  obtain ⟨v,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact closeLoop f rows c m _ prior order v loop

end RustM4.Sheet.SourceSheetSignatureCost
