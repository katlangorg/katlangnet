import Proofs.M4.FactKeys

/-! The declaring vectors grow as publication visits new names.
They do not change who is registered as a provider or which keys
have answers. Those tables are populated later by settlement. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {f t : Facts} {bound : Nat}

private theorem resized (g : graph.Graph) :
    ∀ o : opens.Offers, Returns (fun p => p.2 = (o.provided,o.answers)) (opens.Offers.extend_loop o g) := by
  apply opens.Offers.extend_loop.fixpoint_induct g
    (motive := fun loop => ∀ o : opens.Offers,
      Returns (fun p => p.2 = (o.provided,o.answers)) (loop o))
  · frame_admissible
  · intro loop ih o p run
    dsimp only at run
    split at run
    · obtain ⟨v,_,run⟩ := returned run
      exact ih {o with declaring := v} p run
    cases Result.ok_injective run
    rfl

theorem extended_offers {g o x} (run : opens.Offers.extend o g = .ok x) :
    x.provided = o.provided ∧ x.answers = o.answers := by
  rw [opens.Offers.extend] at run
  obtain ⟨⟨v,a,b⟩,call,run⟩ := returned run
  cases Result.ok_injective run
  exact Prod.mk.inj (resized g o (v,a,b) call)

theorem declared_offers {o k i x} (run : opens.Offers.declare o k i = .ok x) :
    x.provided = o.provided ∧ x.answers = o.answers := by
  rw [opens.Offers.declare] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨a,_⟩,_,run⟩ := returned run
  cases a with
  | none => simp at run
  | some _ =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩

private theorem publish_loop (g : graph.Graph) (s : scope.Scopes) (id : graph.Instance) :
    ∀ it x, Keys x bound → Returns (fun y => Keys y bound) (Facts.publish_loop it x g s id) := by
  apply Facts.publish_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Keys x bound → Returns (fun y => Keys y bound) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨answer,_,run⟩ := returned run
      cases answer with
      | none => exact ih _ _ h _ run
      | some first =>
        dsimp only at run
        split at run
        · obtain ⟨v,put,run⟩ := returned run
          obtain ⟨registered,recorded⟩ := declared_offers put
          refine ih _ {x with offers := v} ?_ _ run
          exact ⟨h.size,h.candidates,h.absent,h.branches,h.recovered,h.offered,
            registered.symm ▸ h.provided,recorded.symm ▸ h.answers⟩
        exact ih _ _ h _ run

theorem Keys.publish {g s id} (h : Keys f bound) (run : Facts.publish f g s id = .ok t) :
    Keys t bound := by
  rw [Facts.publish] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact publish_loop g s id _ _ h _ run

end RustM4.Lookup.Census
