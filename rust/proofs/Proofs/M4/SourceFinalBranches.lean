import Proofs.M4.SourceBranchProjection

/-! Final projection records references and open answers without changing
the summary vector. Recovery can then redirect a pending transparent row.
Track one handle through those edits, without requiring that it exists. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace BranchFacts

open Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {f t : Facts} {j : graph.Instance}

private theorem openTargets (g : graph.Graph) (s : scope.Scopes) :
    ∀ it (x : Facts) c, Returns (fun p => p.1.summaries = x.summaries)
      (project_final_loop0_loop0 it g s.levels s.order s.earlier s.start s.regions s.unused
        s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads x c) := by
  apply project_final_loop0_loop0.fixpoint_induct g s.levels s.order s.earlier s.start s.regions
    s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads
    (motive := fun loop => ∀ it x c,
      Returns (fun p => p.1.summaries = x.summaries) (loop it x c))
  · frame_admissible
  intro loop ih it x c out run
  dsimp only at run
  obtain ⟨⟨target,next⟩,_,run⟩ := returned run
  cases target
  · cases Result.ok_injective run
    rfl
  obtain ⟨⟨_,_,_⟩,record,run⟩ := returned run
  exact (ih next _ _ out run).trans (reference_summaries (path_record record))

/-- The two meter exits return the table before the level or after its
open targets. Neither changes the summaries. -/
private theorem levels (g : graph.Graph) (s : scope.Scopes) :
    ∀ it (x : Facts) m, Returns (fun p => p.1.summaries = x.summaries)
      (project_final_loop0 it g s.levels s.order s.earlier s.start s.regions s.unused
        s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads x m) := by
  apply project_final_loop0.fixpoint_induct g s.levels s.order s.earlier s.start s.regions
    s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads
    (motive := fun loop => ∀ it x m,
      Returns (fun p => p.1.summaries = x.summaries) (loop it x m))
  · frame_admissible
  intro loop ih it x m out run
  dsimp only at run
  obtain ⟨⟨id,next⟩,_,run⟩ := returned run
  cases id
  · cases Result.ok_injective run
    rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨paid,_⟩,_,run⟩ := returned run
  cases paid
  · cases Result.ok_injective run
    rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,step,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨it',_,run⟩ := returned run
  obtain ⟨⟨y,c⟩,opens,run⟩ := returned run
  have same : y.summaries = x.summaries :=
    (openTargets g s it' _ _ (y,c) opens).trans (project step)
  obtain ⟨⟨settled,_⟩,_,run⟩ := returned run
  cases settled
  · cases Result.ok_injective run
    exact same
  exact (ih next _ _ out run).trans same

private theorem projection {g s m w} (call : solve.project_final g s f m = .ok (t,w)) :
    t.summaries = f.summaries := by
  unfold solve.project_final at call
  obtain ⟨_,_,call⟩ := returned call
  exact levels g s _ f m (t,w) call

set_option maxHeartbeats 1300000 in
private theorem recovery (g : graph.Graph) (s : scope.Scopes) (j : graph.Instance) :
    ∀ it x, BranchAt j x → Returns (BranchAt j)
      (deferred.Facts.recover_opened_loop it x g s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads) := by
  apply deferred.Facts.recover_opened_loop.fixpoint_induct g s.levels s.order s.earlier s.start
    s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads
    (motive := fun loop => ∀ it x, BranchAt j x → Returns (BranchAt j) (loop it x))
  · frame_admissible
  intro loop ih it x h out run
  dsimp only at run
  obtain ⟨⟨item,next⟩,_,run⟩ := returned run
  cases item with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih next x h out run
    obtain ⟨a,read,run⟩ := returned run
    split at run
    · exact ih next x h out run
    split at run
    case isFalse => exact ih next x h out run
    obtain ⟨pending,test,run⟩ := returned run
    cases pending
    · exact ih next x h out run
    have other : id ≠ j := by
      intro eq
      subst id
      rw [(h a (slot.mp read)).2] at test
      cases Result.ok_injective test
    simp only [↓reduceIte] at run
    split at run
    · exact ih next x h out run
    obtain ⟨_,_,run⟩ := returned run
    split at run <;> try exact ih next x h out run
    split at run
    · exact ih next x h out run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,usable⟩,_,run⟩ := returned run
    cases usable
    · exact ih next x h out run
    obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    obtain ⟨_,set,run⟩ := returned run
    exact ih next _ ((h.put write _ (fun eq => (other eq).elim)).endpoint set) out run

private theorem BranchAt.recover {g s} (h : BranchAt j f)
    (call : deferred.Facts.recover_opened f g s = .ok t) : BranchAt j t := by
  unfold deferred.Facts.recover_opened at call
  obtain ⟨_,_,call⟩ := returned call
  exact recovery g s j _ f h t call

private theorem BranchAt.finish {g s u m w} (h : BranchAt j f)
    (call : solve.finish g s f m = .ok (u,t,w)) : BranchAt j t := by
  unfold solve.finish at call
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,complete⟩,_,call⟩ := returned call
  obtain ⟨⟨x,meter⟩,final,call⟩ := returned call
  have projected : BranchAt j x := by
    unfold BranchAt
    rw [projection final]
    exact h
  change (if core.option.Option.is_some meter.failure then Result.ok (_,_,meter) else _) =
    Result.ok (u,t,w) at call
  split at call
  · cases Result.ok_injective call
    exact projected
  cases complete
  · cases Result.ok_injective call
    exact projected
  obtain ⟨empty,_,call⟩ := returned call
  cases empty with
  | true => cases Result.ok_injective call; exact projected
  | false =>
    obtain ⟨_,step,call⟩ := returned call
    have recovered := projected.recover step
    cases Result.ok_injective call
    exact recovered

end BranchFacts

open BranchFacts

/-- Solver finalization preserves a rowless calculation at any handle.
The premise and conclusion both allow the summary slot to be absent. -/
theorem source_final_branches {g : graph.Graph} {s u : scope.Scopes} {f t : «structure».Facts}
    {m w : budget.Meter} {j : graph.Instance}
    (call : «structure».solve.finish g s f m = .ok (u,t,w))
    (before : ∀ a, f.summary j = .ok a → a.row = none ∧ a.link = .Calculation) :
    ∀ a, t.summary j = .ok a → a.row = none ∧ a.link = .Calculation := by
  have start : BranchAt j f := fun a get => before a (slot.mpr get)
  exact fun a get => start.finish call a (slot.mp get)

end RustM4.SourceAdmission
