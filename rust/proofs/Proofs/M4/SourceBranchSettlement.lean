import Proofs.M4.SourceBranchOrder
import Proofs.M4.SourceFinalBranches

/-! The primary summary table comes from the current graph. The last
solver pass preserves branch fields whether or not a subsequent input
ordering pass runs. The loop over changing tables is a separate premise. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Access.Root
open katlang_kernel.«structure»

def RoundSteps (g : graph.Graph) : Prop :=
  ∀ count s x l m q, BranchRows g x →
    Returns (fun p => BranchRows g p.2.1) (solve.run_loop0 g s x l m count q)

variable {f t : «structure».Facts}

private theorem after_solver {g s u l k m m'} (h : BranchRows g f)
    (rounds : RoundSteps g)
    (call : solve.run g s f l m = .ok (u,t,k,m')) : BranchRows g t := by
  rw [solve.run] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨room,_⟩,_,call⟩ := returned call
  cases room
  case false => cases Result.ok_injective call; exact h
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨ready,_⟩,_,call⟩ := returned call
  cases ready
  case false => cases Result.ok_injective call; exact h
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨a,x,b,clock⟩,process,call⟩ := returned call
  have indexed : BranchRows g x := rounds _ s f _ _ _ h (a,x,b,clock) process
  change (if core.option.Option.is_none clock.failure then (do
    let (u',t',c') ← solve.finish g a x clock
    .ok (u',t',b,c')) else .ok (a,x,b,clock)) = Result.ok (u,t,k,m') at call
  split at call
  · obtain ⟨⟨_,_,_⟩,done,call⟩ := returned call
    cases Result.ok_injective call
    intro j b get kind
    exact source_final_branches done (indexed j b get kind)
  cases Result.ok_injective call
  exact indexed

theorem after_rounds {g s u l k m m' p} (start : Facts.empty p = .ok f)
    (call : «structure».settle g s f l m = .ok (u,t,k,m')) (rounds : RoundSteps g) :
    BranchRows g t := by
  obtain ⟨_,grow,init,_⟩ := initial_branches start call
  rw [«structure».settle,grow,bind_ok] at call
  obtain ⟨⟨a,x,b,clock⟩,run,call⟩ := returned call
  have indexed := after_solver init rounds run
  change (if core.option.Option.is_none clock.failure then (do
    let (fresh,next) ← «structure».order.Facts.order_inputs x g a
    let empty ← alloc.vec.Vec.is_empty next.regions
    if empty then .ok (next,fresh,b,clock)
    else do
      let z ← «structure».deferred.Facts.opened_verdicts fresh g next
      .ok (z,fresh,b,clock))
    else .ok (a,x,b,clock)) = Result.ok (u,t,k,m') at call
  split at call
  · obtain ⟨⟨_,_⟩,order,call⟩ := returned call
    obtain ⟨empty,_,call⟩ := returned call
    cases empty with
    | true => cases Result.ok_injective call; exact indexed.order_inputs order
    | false =>
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact indexed.order_inputs order
  cases Result.ok_injective call
  exact indexed

end RustM4.SourceAdmission
