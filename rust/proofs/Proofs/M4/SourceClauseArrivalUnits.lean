import Proofs.M4.SourceClauseArrivalPublish

/-! The keys in a domain retain their order. A successful local choice publishes at exactly those keys. -/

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

private theorem domain_loop (sys : signature.System) (ks : List signature.Key) :
    ∀ (it : Cursor signature.Key) i u v, Rest it.iter ks → it.count.val + ks.length ≤ Usize.max →
    Returns (fun p => p.2.2.val = v.val ++ ks) (signature.components.Domain.of_loop0 it sys i u v) := by
  induction ks with
  | nil =>
    intro it i u v rest room out call
    rw [signature.components.Domain.of_loop0.eq_def,last rest,bind_ok] at call
    cases Result.ok_injective call
    simp
  | cons k ks ih =>
    intro it i u v rest room out call
    obtain ⟨it',next,rest',step⟩ := advance rest room
    simp only [List.length_cons] at room
    rw [signature.components.Domain.of_loop0.eq_def,next,bind_ok] at call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    rw [ih _ _ _ _ rest' (by omega) _ call,Host.pushedAny push]
    simp

theorem domain {d} (call : signature.components.Domain.of sys keys = .ok d) :
    d.keys.val = keys.val := by
  unfold signature.components.Domain.of at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_,_⟩,run,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact domain_loop _ _ ⟨⟨keys,0⟩,0#usize⟩ _ _ _ (rest_start _) (by simp) _ run

def ReadyFor (x : Ledger g) (c : signature.Selection) (r : Reading) :=
  Bare g c.system ∧ Flat g 0 ∧ Listed x.allows c.answers.val ∧ Listed x.allows r.cells.val

def Continued (x : Ledger g) (d : signature.Selection) (h : graph.Graph) (b : Reading) :=
  ∃ z : Ledger h, x.Extends z ∧ ReadyFor z d b

theorem ReadyFor.refl (ok : ReadyFor x c r) : Continued x c g r := ⟨x,x.refl,ok⟩

theorem ReadyFor.later (ok : ReadyFor x c r) (step : x.Extends z)
    (next : Listed z.allows b.cells.val) : ReadyFor z c b :=
  ⟨step.bare ok.1,step.1 _ ok.2.1,ok.2.2.1.more step,next⟩

theorem ReadyFor.written (ok : ReadyFor x c r)
    (use : d.system = c.system ∧ Listed x.allows d.answers.val ∧ Listed x.allows b.cells.val) :
    ReadyFor x d b := ⟨by rw [use.1]; exact ok.1,ok.2.1,use.2⟩

theorem local_choice (old : ReadyFor x c r) {v}
    (call : Selection.local c g s r keys m = .ok (v,d,h,b,n)) : Continued x d h b := by
  unfold Selection.local at call
  obtain ⟨domain',made,call⟩ := returned call
  simp only at call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact old.refl
  split at call
  · obtain ⟨⟨g1,r1,_⟩,one,call⟩ := returned call
    have result : ∃ z : Ledger g1, x.Extends z ∧ Listed z.allows r1.cells.val := by
      split at one
      · obtain ⟨_,_,one⟩ := returned one
        obtain ⟨⟨_,_,_⟩,run,one⟩ := returned one
        cases Result.ok_injective one
        exact component old.1 old.2.1 old.2.2.2 run
      obtain ⟨⟨_,_,_⟩,run,one⟩ := returned one
      cases Result.ok_injective one
      exact classify old.1 old.2.1 old.2.2.2 run
    obtain ⟨z,step,next⟩ := result
    have valid := old.later step next
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_,_⟩,run,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨z,step,valid.written (locally valid.2.2.1 next _ _ _ run)⟩
  obtain ⟨⟨a,_,_,_⟩,run,call⟩ := returned call
  obtain ⟨z,step,next,paid⟩ := search old.1 old.2.1 old.2.2.2 run
  have valid := old.later step next
  rw [domain made] at paid
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨⟨_,_⟩,save,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨z,step,valid.written (publish valid.2.2.1 next (vs := alloc.vec.Vec.deref a.chosen)
      (by rw [deref_val]; exact paid) save)⟩
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨z,step,valid⟩

end RustM4.Configured.SourceClauseArrival.Nesting
