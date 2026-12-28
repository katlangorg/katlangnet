import Proofs.M4.Pruning
import Proofs.M4.Remaining

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {a : Assignment} {s : Reading} {t : Frontier} {links : Slice Key}
variable {xs : SearchSpace} {goal : Goal}

/-- One decision keeps exactly the viable extensions. This covers the
early counterfactual exit as well as forced, split and complete trials. -/
theorem transition (stack : Stack t.stack xs) (bound : shape links.val.length (a::xs))
    (distinct : Separate (a::xs)) (room : ∀ k ∈ links.val, k.val < s.cells.val.length)
    (small : links.val.length + 2 ≤ Usize.max) (proof : Certified goal a t.before s links.val) :
    ∃ answer u work, signature.search.Frontier.decide t links s a = .ok (answer,u) ∧
      u.before = t.before ∧ Stack u.stack work ∧
      AdvancesOnce links.val.length goal (a::xs) work answer := by
  unfold Certified at proof
  split at proof
  next bad =>
    refine ⟨none,t,xs,?_,rfl,stack,refused bound distinct proof⟩
    cases prev : t.before with
    | none => simp [prev] at bad
    | some b =>
      simp [prev] at bad
      simp [signature.search.Frontier.decide,prev,disproved_test room,bad]
  next ok =>
    have live : ∀ b, t.before = some b →
        signature.search.Assignment.refuted a links s b = .ok false := by
      intro b h
      simpa [h,disproved_test room] using ok
    have budget : xs.length + 2 ≤ Usize.max := by have := bound.2.1;omega
    obtain ⟨answer,u,work,run,prior,new,same,two,lengths,adv⟩ :=
      frontier stack bound.1.symm room budget live
    exact ⟨answer,u,work ++ xs,run,prior,new,
      smaller_space bound distinct proof same two lengths adv⟩

end RustM4.Support
