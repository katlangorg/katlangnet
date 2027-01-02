import Proofs.M4.SourceClauseArrivalComposed

/-! A ballot adds only binders. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open signature.equations
variable {x y : signature.lists.Lists} {eq : signature.Equation}

private theorem votes (r : Rates g w []) : ∀ it names (out : alloc.vec.Vec graph.Pattern), Links g w [] out.val →
    Returns (fun b => Advances g w b.2) (Ballot.result_loop it g names out) := by
  apply Ballot.result_loop.fixpoint_induct g (motive := fun loop =>
    ∀ it names (out : alloc.vec.Vec graph.Pattern), Links g w [] out.val → Returns (fun b => Advances g w b.2) (loop it names out))
  · frame_admissible
  intro loop ih it names out good result call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none =>
    obtain ⟨⟨_,_⟩,sig,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨_,next,step,_⟩ := r.add good sig
    exact ⟨_,next,step⟩
  | some pair =>
    obtain ⟨_,p⟩ := pair
    cases p with
    | none => exact ih _ _ _ good _ call
    | some p =>
      simp only [uncurry_apply_pair] at call
      cases kind : p.kind <;> rw [kind] at call
      case Bind =>
        obtain ⟨o,_,call⟩ := returned call
        cases o with
        | some => cases Result.ok_injective call; exact r.refl
        | none =>
          obtain ⟨⟨_,_⟩,_,call⟩ := returned call
          obtain ⟨_,push,call⟩ := returned call
          refine ih _ _ _ ?_ _ call
          rw [Host.pushedAny push]
          exact good.append (leaf rfl).2
      all_goals exact ih _ _ _ good _ call

theorem Rates.ballot {b y z u} (r : Rates g w []) (call : Ballot.result b g y = .ok (z,h,u)) :
    Advances g w h := by
  unfold Ballot.result at call
  split at call
  · obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    cases o with
    | some => cases Result.ok_injective call; exact r.refl
    | none =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,run,call⟩ := returned call
      cases Result.ok_injective call
      exact votes r _ _ _ (by change Links _ _ _ []; simp [Links,children]) _ run
  cases Result.ok_injective call
  exact r.refl

end RustM4.Configured.SourceClauseArrival.Nesting
