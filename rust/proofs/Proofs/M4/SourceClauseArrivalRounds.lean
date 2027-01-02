import Proofs.M4.SourceClauseArrivalPairs

/-! A simultaneous round charges the corresponding key before advancing its iterator. -/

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

private theorem combined {q cs cells un wait rounds classes} (ks : List signature.Key) :
    ∀ it g m next (x : Ledger g) (done : List signature.Key), Bare g sys →
      Rest it ks → done.length = next.val.length → Paired x.allows done next.val →
      ∀ out h n, Reading.step_loop it q cs cells un wait rounds classes g s sys m next =
        .ok (out,h,n) →
      ∃ z : Ledger h, x.Extends z ∧ Paired z.allows (done ++ ks) out.val := by
  induction ks with
  | nil =>
    intro it g m next x done good rest len prior out h n run
    rw [Reading.step_loop.eq_def,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨x,x.refl,by rw [List.append_nil]; exact prior⟩
  | cons k ks ih =>
    intro it g m v x done good rest len prior out h n run
    obtain ⟨it',step,rest'⟩ := RustM2.more rest
    rw [Reading.step_loop.eq_def,step,bind_ok] at run
    obtain ⟨⟨a,g1,m1⟩,read,run⟩ := returned run
    obtain ⟨y,keep,allow⟩ := x.read good read
    simp only [uncurry_apply_pair] at run
    split at run
    · cases Result.ok_injective run
      refine ⟨y,keep,fun i j a _ get => ?_⟩
      change ([] : List (Option signature.Answer))[i]? = _ at get
      simp at get
    obtain ⟨v',push,run⟩ := returned run
    have same := Host.pushedAny push
    obtain ⟨z,more,ok⟩ := ih _ _ _ _ y (done ++ [k]) (keep.bare good) rest'
      (by simp [same,len]) (by rw [same]; exact (prior.more keep).append len allow) _ _ _ run
    exact ⟨z,keep.trans more,by simpa using ok⟩

private theorem round_step (good : Bare g sys) (old : Listed x.allows r.cells.val) {out}
    (call : Reading.step r g s sys keys m = .ok (out,b,h,n)) :
    ∃ z : Ledger h, x.Extends z ∧ Listed z.allows b.cells.val ∧ Paired z.allows keys.val out.val := by
  unfold Reading.step at call
  obtain ⟨_,_,call⟩ := returned call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨z,step,paid⟩ := combined _ _ _ _ _ x [] good (rest_start _) rfl
    (fun i j _ get => by simp at get) _ _ _ run
  exact ⟨z,step,old.more step,paid⟩

def Supported (x : Ledger g) (out : Reading × graph.Graph × budget.Meter) :=
  ∃ z : Ledger out.2.1, x.Extends z ∧ Listed z.allows out.1.cells.val

private theorem settle (s sys keys) : ∀ r g m saved age width (x : Ledger g),
    Bare g sys → Listed x.allows r.cells.val →
    Returns (Supported x) (Reading.settle_loop r g s sys keys m saved age width) := by
  apply Reading.settle_loop.fixpoint_induct s sys keys
    (motive := fun loop => ∀ r g m saved age width (x : Ledger g),
      Bare g sys → Listed x.allows r.cells.val → Returns (Supported x) (loop r g m saved age width))
  · frame_admissible
  intro loop ih r g m saved age width x good old result call
  obtain ⟨⟨v,r1,g1,m1⟩,run,call⟩ := returned call
  obtain ⟨y,keep,seen,paid⟩ := round_step good old run
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,reset,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨y,keep,seen.reset (o := none) (fun _ _ e => nomatch e) reset⟩
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,install,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨y,keep,seen.install (vs := alloc.vec.Vec.deref v) (by rwa [deref_val]) install⟩
  obtain ⟨_,install,call⟩ := returned call
  have next := seen.install (vs := alloc.vec.Vec.deref v) (by rwa [deref_val]) install
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,reset,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨y,keep,next.reset (o := none) (fun _ _ e => nomatch e) reset⟩
  obtain ⟨_,_,call⟩ := returned call
  have after : Supported y result → Supported x result := by
    rintro ⟨z,more,ok⟩
    exact ⟨z,keep.trans more,ok⟩
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    exact after (ih _ _ _ _ _ _ y (keep.bare good) next result call)
  exact after (ih _ _ _ _ _ _ y (keep.bare good) next result call)

theorem component (good : Bare g sys) (zero : Flat g 0) (old : Listed x.allows r.cells.val)
    {recurs} (call : Reading.component r g s sys keys recurs m = .ok (b,h,n)) :
    ∃ z : Ledger h, x.Extends z ∧ Listed z.allows b.cells.val := by
  unfold Reading.component at call
  obtain ⟨a,closed,call⟩ := returned call
  unfold signature.shapes.answer at closed
  obtain ⟨_,_,closed⟩ := returned closed
  cases Result.ok_injective closed
  obtain ⟨_,reset,call⟩ := returned call
  obtain ⟨⟨v,r1,g1,m1⟩,step,call⟩ := returned call
  obtain ⟨y,keep,seen,paid⟩ := round_step good
    (old.reset (fun _ _ e => by cases e; exact .inl zero) reset) step
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,reset,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨y,keep,seen.reset (o := none) (fun _ _ e => nomatch e) reset⟩
  obtain ⟨_,install,call⟩ := returned call
  have next := seen.install (vs := alloc.vec.Vec.deref v) (by rwa [deref_val]) install
  split at call
  swap
  · cases Result.ok_injective call; exact ⟨y,keep,next⟩
  obtain ⟨_,_,call⟩ := returned call
  split at call
  swap
  · cases Result.ok_injective call; exact ⟨y,keep,next⟩
  unfold Reading.settle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨z,more,ok⟩ := settle _ _ _ _ _ _ _ _ _ y (keep.bare good) next _ call
  exact ⟨z,keep.trans more,ok⟩

end RustM4.Configured.SourceClauseArrival.Nesting
