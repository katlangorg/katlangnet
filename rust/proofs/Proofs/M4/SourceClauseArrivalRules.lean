import Proofs.M4.SourceClauseArrivalTrials

/-! Search may retain an earlier snapshot after more trials. Its entries still belong to the same keys. -/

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

open signature.search
variable {d : signature.components.Domain}

theorem Listed.snapshot (old : Listed P r.cells.val) {out}
    (call : Reading.snapshot r keys = .ok out) : Paired P keys.val out.val := by
  suffices all : ∀ (ks : List signature.Key) (it : Iter signature.Key)
      (v : alloc.vec.Vec (Option signature.Answer)) (done : List signature.Key), Rest it ks →
      done.length = v.val.length → Paired P done v.val →
      Reading.snapshot_loop it r v = .ok out → Paired P (done ++ ks) out.val by
    unfold Reading.snapshot at call
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
    exact all _ _ _ [] (rest_start _) rfl (fun _ _ _ hit => by simp at hit) call
  intro ks
  induction ks with
  | nil =>
    intro it v done rest len ok run
    rw [Reading.snapshot_loop.eq_def,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    simpa using ok
  | cons k ks ih =>
    intro it v done rest len ok run
    obtain ⟨_,step,more⟩ := RustM2.more rest
    rw [Reading.snapshot_loop.eq_def,step,bind_ok] at run
    obtain ⟨_,get,run⟩ := returned run
    obtain ⟨v1,push,run⟩ := returned run
    have same := Host.pushedAny push
    have after := ih _ v1 (done ++ [k]) more (by simp [same,len])
      (by rw [same]; exact ok.append len (old.get get)) run
    simpa using after

private theorem supporting (d s sys a) : ∀ p g r m v (x : Ledger g), Bare g sys →
    Flat g 0 → Listed x.allows r.cells.val →
    Returns (fun t => ∃ z : Ledger t.2.1, x.Extends z ∧ Listed z.allows t.2.2.1.cells.val)
      (Domain.support_loop p d g s sys r m a v) := by
  apply Domain.support_loop.fixpoint_induct d s sys a
    (motive := fun loop => ∀ p g r m v (x : Ledger g), Bare g sys → Flat g 0 →
      Listed x.allows r.cells.val →
      Returns (fun t => ∃ z : Ledger t.2.1, x.Extends z ∧ Listed z.allows t.2.2.1.cells.val)
        (loop p g r m v))
  · frame_admissible
  intro loop ih p g r m v x good zero old result call
  obtain ⟨⟨o,_,_,_,_⟩,run,call⟩ := returned call
  obtain ⟨y,step,next⟩ := trial good zero old run
  cases o with
  | none => cases Result.ok_injective call; exact ⟨y,step,next⟩
  | some =>
    obtain ⟨u,_,call⟩ := returned call
    cases u with
    | Unsupported => cases Result.ok_injective call; exact ⟨y,step,next⟩
    | Grounded | Undetermined =>
      obtain ⟨z,more,ok⟩ := ih _ _ _ _ _ y (step.bare good) (step.1 _ zero) next _ call
      exact ⟨z,step.trans more,ok⟩

private theorem support (good : Bare g sys) (zero : Flat g 0) (old : Listed x.allows r.cells.val)
    {a v} (call : Domain.support d g s sys r m a = .ok (v,h,b,n)) :
    ∃ z : Ledger h, x.Extends z ∧ Listed z.allows b.cells.val := by
  unfold Domain.support at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact supporting _ _ _ _ _ _ _ _ _ x good zero old _ call

private theorem recorded {a v c t} (ok : Paired P ks a.chosen.val) (paid : Paired P ks v.val)
    (call : Rule.record a t v = .ok c) : Paired P ks c.chosen.val := by
  unfold Rule.record at call
  cases t with
  | Grounded =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact paid
  | Undetermined | Unsupported => cases Result.ok_injective call; exact ok

private theorem enumerated (i v v1 s sys) : ∀ p g r m rule (x : Ledger g), Bare g sys →
    Flat g 0 → Listed x.allows r.cells.val → Paired x.allows v.val rule.chosen.val →
    Returns (fun t => ∃ z : Ledger t.1, x.Extends z ∧ Listed z.allows t.2.1.cells.val ∧
      Paired z.allows v.val t.2.2.2.chosen.val) (Domain.enumerate_loop p i v v1 g s sys r m rule) := by
  apply Domain.enumerate_loop.fixpoint_induct i v v1 s sys
    (motive := fun loop => ∀ p g r m rule (x : Ledger g), Bare g sys → Flat g 0 →
      Listed x.allows r.cells.val → Paired x.allows v.val rule.chosen.val →
      Returns (fun t => ∃ z : Ledger t.1, x.Extends z ∧ Listed z.allows t.2.1.cells.val ∧
        Paired z.allows v.val t.2.2.2.chosen.val) (loop p g r m rule))
  · frame_admissible
  intro loop ih p g r m rule x good zero old saved result call
  obtain ⟨⟨o,_,_,_,_⟩,run,call⟩ := returned call
  obtain ⟨y,step,next⟩ := trial good zero old run
  have before := saved.more step
  cases o with
  | none => cases Result.ok_injective call; exact ⟨y,step,next,before⟩
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    swap
    · obtain ⟨z,more,ok⟩ := ih _ _ _ _ _ y (step.bare good) (step.1 _ zero) next
        (by exact before) result call
      exact ⟨z,step.trans more,ok⟩
    obtain ⟨_,snap,call⟩ := returned call
    have fresh := next.snapshot snap
    rw [deref_val] at fresh
    obtain ⟨⟨_,_,_,_⟩,walk,call⟩ := returned call
    obtain ⟨z,more,after⟩ := support (step.bare good) (step.1 _ zero) next walk
    obtain ⟨_,mark,call⟩ := returned call
    have paid := recorded (before.more more) (fresh.more more) mark
    have both := step.trans more
    split at call
    · cases Result.ok_injective call; exact ⟨z,both,after,paid⟩
    obtain ⟨final,ext,ok⟩ := ih _ _ _ _ _ z (both.bare good) (both.1 _ zero) after paid result call
    exact ⟨final,both.trans ext,ok⟩

theorem solve (good : Bare g sys) (zero : Flat g 0) (old : Listed x.allows r.cells.val)
    {v} (call : Domain.solve d g s sys r m = .ok (v,h,b,n)) :
    ∃ z : Ledger h, x.Extends z ∧ Listed z.allows b.cells.val ∧ Paired z.allows d.keys.val v.chosen.val := by
  unfold Domain.solve at call
  obtain ⟨_,new,call⟩ := returned call
  cases Result.ok_injective new
  obtain ⟨⟨_,_,_,_⟩,run,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  unfold Domain.enumerate at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨z,step,next,paid⟩ := enumerated _ _ _ _ _ _ _ _ _ _ x good zero old
    (by intro i k a _ hit; change ([] : List (Option signature.Answer))[i]? = _ at hit; simp at hit) _ run
  split at call <;> cases Result.ok_injective call <;> exact ⟨z,step,next,paid⟩

end RustM4.Configured.SourceClauseArrival.Nesting
