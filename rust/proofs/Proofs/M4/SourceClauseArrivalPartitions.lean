import Proofs.M4.SourceClauseArrivalJoint

/-! Thread a single ledger from one component to the next and through the joint classifications. -/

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

theorem Continued.before (step : x.Extends z) (later : Continued z c a r) :
    Continued x c a r := by
  obtain ⟨_,keep,next⟩ := later
  exact ⟨_,step.trans keep,next⟩

private theorem units0 (s gs) : ∀ c g r m rs i (x : Ledger g), ReadyFor x c r →
    Returns (fun p => Continued x p.1 p.2.1 p.2.2.1)
      (Selection.unit_loop0 c g s r m gs rs i) := by
  apply Selection.unit_loop0.fixpoint_induct s gs
    (motive := fun loop => ∀ c g r m rs i (x : Ledger g), ReadyFor x c r →
      Returns (fun p => Continued x p.1 p.2.1 p.2.2.1) (loop c g r m rs i))
  · frame_admissible
  intro loop ih c g r m rs i x old out call
  dsimp only at call
  split at call
  swap
  · cases Result.ok_injective call; exact old.refl
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact old.refl
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨c1,g1,r1,_,_⟩,one,call⟩ := returned call
    have result : Continued x c1 g1 r1 := by
      split at one
      swap
      · cases Result.ok_injective one; exact old.refl
      obtain ⟨_,_,one⟩ := returned one
      split at one
      · obtain ⟨_,_,one⟩ := returned one
        obtain ⟨_,_,one⟩ := returned one
        cases Result.ok_injective one; exact old.refl
      obtain ⟨⟨_,_,_,_,_⟩,run,one⟩ := returned one
      obtain ⟨_,_,one⟩ := returned one
      cases Result.ok_injective one
      exact local_choice old run
    obtain ⟨y,step,next⟩ := result
    obtain ⟨_,_,call⟩ := returned call
    exact (ih _ _ _ _ _ _ y next out call).before step

private theorem units1 (s gs) : ∀ it c g r m (x : Ledger g), ReadyFor x c r →
    Returns (fun p => Continued x p.1 p.2.1 p.2.2.1)
      (Selection.unit_loop1 it c g s r m gs) := by
  apply Selection.unit_loop1.fixpoint_induct s gs
    (motive := fun loop => ∀ it c g r m (x : Ledger g), ReadyFor x c r →
      Returns (fun p => Continued x p.1 p.2.1 p.2.2.1) (loop it c g r m))
  · frame_admissible
  intro loop ih it c g r m x old out call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact old.refl
  | some =>
    dsimp only at call
    split at call
    swap
    · exact ih _ _ _ _ _ x old _ call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    swap
    · exact ih _ _ _ _ _ x old _ call
    obtain ⟨⟨_,_,_,_⟩,run,call⟩ := returned call
    obtain ⟨y,step,next⟩ := joint old run
    exact (ih _ _ _ _ _ y next _ call).before step

theorem unit (old : ReadyFor x c r)
    (call : Selection.unit c g s r keys m = .ok (d,h,b,n)) : Continued x d h b := by
  unfold Selection.unit at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,run,call⟩ := returned call
  obtain ⟨y,step,next⟩ := units0 _ _ _ _ _ _ _ _ x old _ run
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (units1 _ _ _ _ _ _ _ y next _ call).before step

end RustM4.Configured.SourceClauseArrival.Nesting
