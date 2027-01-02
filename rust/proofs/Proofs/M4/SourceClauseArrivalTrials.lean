import Proofs.M4.SourceClauseArrivalRounds

/-! Waiting on a guard and assigning a classification do not move answers between keys. -/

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

theorem fix_cells {k v} (call : Reading.fix r k v = .ok b) : b.cells = r.cells := by
  unfold Reading.fix at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o <;> cases Result.ok_injective call <;> rfl

private theorem fixed {trial} (call : Assignment.install trial keys r = .ok b) :
    b.cells = r.cells := by
  suffices all : ∀ it r, Returns (fun b => b.cells = r.cells) (Assignment.install_loop it trial r) by
    unfold Assignment.install at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact all _ _ _ call
  apply Assignment.install_loop.fixpoint_induct trial
    (motive := fun loop => ∀ it r, Returns (fun b => b.cells = r.cells) (loop it r))
  · frame_admissible
  intro loop ih it r b call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; rfl
  | some =>
    obtain ⟨v,_,call⟩ := returned call
    cases v with
    | none => exact ih _ _ _ call
    | some =>
      obtain ⟨_,fix,call⟩ := returned call
      exact (ih _ _ _ call).trans (fix_cells fix)

private theorem waited {p i v}
    (call : Reading.wait_for_guards r g sys p i keys = .ok (v,b)) : b.cells = r.cells := by
  unfold Reading.wait_for_guards at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private theorem groups (s sys v i) : ∀ it r g m (x : Ledger g),
    Bare g sys → Flat g 0 → Listed x.allows r.cells.val →
      Returns (Supported x) (Reading.classify_loop it r g s sys m v i) := by
  apply Reading.classify_loop.fixpoint_induct s sys v i
    (motive := fun loop => ∀ it r g m (x : Ledger g), Bare g sys → Flat g 0 →
      Listed x.allows r.cells.val → Returns (Supported x) (loop it r g m))
  · frame_admissible
  intro loop ih it r g m x good zero old result call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact ⟨x,x.refl,old⟩
  | some =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    swap
    · cases Result.ok_injective call
      exact ⟨x,x.refl,old⟩
    obtain ⟨⟨_,r1⟩,wait,call⟩ := returned call
    have again : Listed x.allows r1.cells.val := by rw [waited wait]; exact old
    simp only [uncurry_apply_pair] at call
    split at call
    · exact ih _ _ _ _ x good zero again _ call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_,_⟩,run,call⟩ := returned call
    obtain ⟨y,step,next⟩ := component good zero again run
    obtain ⟨z,more,ok⟩ := ih _ _ _ _ y (step.bare good) (step.1 _ zero) next _ call
    exact ⟨z,step.trans more,ok⟩

theorem classify (good : Bare g sys) (zero : Flat g 0) (old : Listed x.allows r.cells.val)
    (call : Reading.classify r g s sys d m = .ok (b,h,n)) :
    ∃ z : Ledger h, x.Extends z ∧ Listed z.allows b.cells.val := by
  unfold Reading.classify at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  refine groups _ _ _ _ _ _ _ _ x good zero ?_ _ call
  exact old

private theorem trials (i v v1 s sys width) : ∀ p g r m (x : Ledger g), Bare g sys →
    Flat g 0 → Listed x.allows r.cells.val →
    Returns (fun t => ∃ z : Ledger t.2.1, x.Extends z ∧ Listed z.allows t.2.2.1.cells.val)
      (Domain.step_loop p i v v1 g s sys r m width) := by
  apply Domain.step_loop.fixpoint_induct i v v1 s sys width
    (motive := fun loop => ∀ p g r m (x : Ledger g), Bare g sys → Flat g 0 →
      Listed x.allows r.cells.val →
      Returns (fun t => ∃ z : Ledger t.2.1, x.Extends z ∧ Listed z.allows t.2.2.1.cells.val)
        (loop p g r m))
  · frame_admissible
  intro loop ih p g r m x good zero old result call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact ⟨x,x.refl,old⟩
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    swap
    · cases Result.ok_injective call; exact ⟨x,x.refl,old⟩
    obtain ⟨r1,install,call⟩ := returned call
    have earlier : Listed x.allows r1.cells.val := by rw [fixed install]; exact old
    obtain ⟨⟨_,_,_⟩,run,call⟩ := returned call
    obtain ⟨y,step,next⟩ := classify good zero earlier run
    simp only [uncurry_apply_pair] at call
    split at call
    · cases Result.ok_injective call; exact ⟨y,step,next⟩
    obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    cases o with
    | none =>
      obtain ⟨z,more,ok⟩ := ih _ _ _ _ y (step.bare good) (step.1 _ zero) next _ call
      exact ⟨z,step.trans more,ok⟩
    | some => cases Result.ok_injective call; exact ⟨y,step,next⟩

theorem trial (good : Bare g sys) (zero : Flat g 0) (old : Listed x.allows r.cells.val)
    {p a p'} (call : Domain.step d g s sys r m p = .ok (a,h,b,n,p')) :
    ∃ z : Ledger h, x.Extends z ∧ Listed z.allows b.cells.val := by
  unfold Domain.step at call
  obtain ⟨_,_,call⟩ := returned call
  exact trials _ _ _ _ _ _ _ _ _ _ x good zero old _ call

end RustM4.Configured.SourceClauseArrival.Nesting
