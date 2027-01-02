import Proofs.M4.SourceClauseArrivalUnits

/-! Only an uncrowded successful region can publish a verdict. Its search used the entire union. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open signature.rounds

variable {x : Ledger g} {z : Ledger h} {r b : Reading} {sys : signature.System}
  {m n : budget.Meter} {keys : Slice signature.Key} {vs : Slice (Option signature.Answer)}
  {ks : List signature.Key} {ys : List (Option signature.Answer)} {o : Option signature.Answer}
  {P : Credit}

open signature.select
variable {c d : signature.Selection}

variable {groups : signature.components.Partition} {part : signature.regions.Region}

theorem decline {links o} (old : ReadyFor x c r)
    (call : Selection.decline c keys links o = .ok d) : ReadyFor x d r := by
  unfold Selection.decline at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact old

theorem separately (old : ReadyFor x c r)
    (call : Selection.refuse_separately c groups part = .ok d) : ReadyFor x d r := by
  suffices all : ∀ it c, ReadyFor x c r → Returns (fun d => ReadyFor x d r)
      (Selection.refuse_separately_loop it c groups) by
    unfold Selection.refuse_separately at call
    obtain ⟨_,_,call⟩ := returned call
    exact all _ c old _ call
  apply Selection.refuse_separately_loop.fixpoint_induct groups
    (motive := fun loop => ∀ it c, ReadyFor x c r → Returns (fun d => ReadyFor x d r) (loop it c))
  · frame_admissible
  intro loop ih it c ok out run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ok
  | some =>
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih _ _ ok _ run
    | some =>
      obtain ⟨_,_,run⟩ := returned run
      split at run <;>
        (obtain ⟨_,_,run⟩ := returned run
         obtain ⟨_,refuse,run⟩ := returned run
         exact ih _ _ (decline ok refuse) _ run)

def Entire (x : Ledger g) (groups : signature.components.Partition) (parts : Slice Usize)
    (v : signature.search.Verdict) :=
  ∀ out, signature.select.union groups parts (Slice.len parts) = .ok out →
    Paired x.allows out.val v.chosen.val

theorem regional {parts v} (old : ReadyFor x c r)
    (call : Selection.region c g s r groups parts m = .ok (v,d,h,b,n)) :
    ∃ z : Ledger h, x.Extends z ∧ ReadyFor z d b ∧
      (n.failure = none → v.failure = none → Entire z groups parts v) := by
  unfold Selection.region at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    obtain ⟨_,all,call⟩ := returned call
    obtain ⟨_,made,call⟩ := returned call
    obtain ⟨⟨_,_,_,_⟩,run,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨y,step,next,paid⟩ := search old.1 old.2.1 old.2.2.2 run
    rw [domain made,deref_val] at paid
    refine ⟨y,step,old.later step next,fun _ _ out read => ?_⟩
    cases Result.ok_injective (all.symm.trans read)
    exact paid
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨v1,g1,r1,m1⟩,run,call⟩ := returned call
    obtain ⟨y,step,next,_⟩ := search old.1 old.2.1 old.2.2.2 run
    have ready := old.later step next
    obtain ⟨⟨_,_,_,_,_⟩,check,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    have stopped : ∀ i w h, budget.Meter.stop i w = .ok h → h.failure ≠ none := by
      intro i w h run
      obtain ⟨_,again,_,bad⟩ := SourceScheduledSettlement.finishes
        ((prior% SourceChoosingClock Configured.SourceChoosing.stop_runs) i w)
      cases Result.ok_injective (again.symm.trans run)
      exact bad
    split at check
    · cases Result.ok_injective check
      simp only [Bool.false_eq_true,↓reduceIte] at call
      obtain ⟨_,stop,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨y,step,ready,fun clean => (stopped _ _ _ stop clean).elim⟩
    · rename_i some_
      obtain ⟨_,_,check⟩ := returned check
      cases Result.ok_injective check
      split at call
      · cases Result.ok_injective call
        exact ⟨y,step,ready,fun _ nil => by simp [some_] at nil⟩
      obtain ⟨_,stop,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨y,step,ready,fun clean => (stopped _ _ _ stop clean).elim⟩

end RustM4.Configured.SourceClauseArrival.Nesting
