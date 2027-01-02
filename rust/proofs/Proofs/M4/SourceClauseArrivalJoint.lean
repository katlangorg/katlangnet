import Proofs.M4.SourceClauseArrivalRegion

/-! The joint choice publishes its first answer vector only at that vector's original positions. -/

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

private theorem write_region {v : signature.search.Verdict} {out} (ready : ReadyFor x c r)
    (all : Entire x groups (alloc.vec.Vec.deref part.open) v)
    (combine : signature.select.union groups (alloc.vec.Vec.deref part.open)
      (alloc.vec.Vec.len part.open) = .ok out)
    (save : Selection.publish c r (alloc.vec.Vec.deref out) (alloc.vec.Vec.deref v.chosen) = .ok (d,b)) :
    ReadyFor x d b := by
  have len : Slice.len (alloc.vec.Vec.deref part.open) = alloc.vec.Vec.len part.open := by
    apply UScalar.eq_of_val_eq
    simp
  unfold Entire at all
  rw [len] at all
  apply ready.written
  apply publish ready.2.2.1 ready.2.2.2 _ save
  rw [deref_val,deref_val]
  exact all out combine

local macro "refusal " run:ident ", " ready:ident ", " keep:ident : tactic => `(tactic|
  (split at $run:ident <;>
    (obtain ⟨_,reject,result⟩ := returned $run
     cases Result.ok_injective result
     first
     | exact ⟨_,$keep,separately $ready reject⟩
     | exact ⟨_,$keep,decline $ready reject⟩)))

set_option maxHeartbeats 1500000 in
theorem joint (old : ReadyFor x c r)
    (call : Selection.joint c g s r groups part m = .ok (d,h,b,n)) : Continued x d h b := by
  unfold Selection.joint at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,reject,call⟩ := returned call
    cases Result.ok_injective call
    exact (separately old reject).refl
  obtain ⟨o,_,call⟩ := returned call
  obtain ⟨⟨c1,g1,r1,m1,v1⟩,one,call⟩ := returned call
  have first : ∃ y : Ledger g1, x.Extends y ∧ ReadyFor y c1 r1 ∧
      (m1.failure = none → v1.failure = none → Entire y groups (alloc.vec.Vec.deref part.open) v1) := by
    cases o with
    | none =>
      obtain ⟨⟨_,_,_,_,_⟩,run,one⟩ := returned one
      cases Result.ok_injective one
      exact regional old run
    | some =>
      cases Result.ok_injective one
      exact ⟨x,x.refl,old,fun _ e => nomatch e⟩
  obtain ⟨y,step,next,all⟩ := first
  simp only [uncurry_apply_pair] at call
  split at call
  · cases Result.ok_injective call; exact ⟨y,step,next⟩
  rename_i clear
  have clean : m1.failure = none := by simpa [core.option.Option.is_some] using clear
  split at call
  swap
  · split at call
    · rename_i free
      obtain ⟨_,join,call⟩ := returned call
      obtain ⟨⟨_,_⟩,save,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨y,step,write_region next (all clean free) join save⟩
    refusal call, next, step
  obtain ⟨⟨o,flag⟩,test,call⟩ := returned call
  have eq : o = v1.failure ∧ (flag = true → o ≠ none) := by
    split at test
    · rename_i no
      cases Result.ok_injective test
      exact ⟨no.symm,by simp⟩
    rename_i yes
    obtain ⟨_,_,test⟩ := returned test
    cases Result.ok_injective test
    exact ⟨rfl,by simp [yes]⟩
  simp only [uncurry_apply_pair] at call
  split at call
  swap
  · split at call
    · rename_i free
      obtain ⟨_,join,call⟩ := returned call
      obtain ⟨⟨_,_⟩,save,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨y,step,write_region next (all clean (eq.1.symm)) join save⟩
    refusal call, next, step
  rename_i retry
  obtain ⟨⟨v2,_,_,_,_⟩,two,call⟩ := returned call
  obtain ⟨z,more,after,_⟩ := regional next two
  have both := step.trans more
  simp only [uncurry_apply_pair] at call
  split at call
  · cases Result.ok_injective call; exact ⟨z,both,after⟩
  obtain ⟨reason,last,call⟩ := returned call
  have bad : reason ≠ none := by
    split at last
    · rename_i yes
      cases Result.ok_injective last
      intro no
      simp [core.option.Option.is_some,no] at yes
    cases Result.ok_injective last
    exact eq.2 retry
  split at call
  · contradiction
  refusal call, after, both

end RustM4.Configured.SourceClauseArrival.Nesting
