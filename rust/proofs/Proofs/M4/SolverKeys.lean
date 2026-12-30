import Proofs.M4.RoundKeys
import Proofs.M4.LastKeys
import Proofs.M4.FactOrder
import Proofs.M4.ExtentKeys

/-! Start with a freshly allocated table. Extend it to the real graph,
then preserve every index through settlement and input ordering.
The theorem includes a stop before allocation or during the solver. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

theorem Kept.solve {g s u l k m m'} (h : Kept base f bound)
    (call : solve.run g s f l m = .ok (u,t,k,m')) : Kept base t bound := by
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
  have indexed : Kept base x bound := kept_rounds g _ s f _ _ _ h (a,x,b,clock) process
  change (if core.option.Option.is_none clock.failure then (do
    let (u',t',c') ← solve.finish g a x clock
    .ok (u',t',b,c')) else .ok (a,x,b,clock)) = Result.ok (u,t,k,m') at call
  split at call
  · obtain ⟨⟨_,_,_⟩,done,call⟩ := returned call
    cases Result.ok_injective call
    exact indexed.finish done
  cases Result.ok_injective call
  exact indexed

theorem Keys.solve {g s u l k m m'} (h : Keys f bound)
    (call : solve.run g s f l m = .ok (u,t,k,m')) : Keys t bound :=
  (h.start.solve call).toKeys

theorem tracked {g s u l k m m' p} (start : Facts.empty p = .ok f)
    (call : «structure».settle g s f l m = .ok (u,t,k,m')) :
    ∃ original, Facts.extend f g s = .ok original ∧ Kept original t g.bodies.val.length := by
  unfold «structure».settle at call
  obtain ⟨_,grow,call⟩ := returned call
  obtain ⟨⟨a,x,b,clock⟩,solve,call⟩ := returned call
  refine ⟨_,grow,?_⟩
  have indexed := (extended start grow).start.solve solve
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

theorem settled {g s u l k m m' p} (start : Facts.empty p = .ok f)
    (call : «structure».settle g s f l m = .ok (u,t,k,m')) : Keys t g.bodies.val.length := by
  obtain ⟨_,_,h⟩ := tracked start call
  exact h.toKeys

end RustM4.Lookup.Census
