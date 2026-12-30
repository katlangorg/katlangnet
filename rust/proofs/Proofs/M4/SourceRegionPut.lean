import Proofs.M4.SourceRegionRows

/-! The returned collector chooses the new list and the place to
record. A module or a parent level starts at zero. The actual prefix
provides space for a fresh place, even when some children were skipped. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph HostRules
open HostRules.Regions

variable {g : graph.Graph} {r : Network} {i : graph.Node} {p : Part}
    {s : admission.order.Order} {t u : Store} {links : Aliases} {m w : Meter}
    {xs ys : List Part}

theorem put_region (order : s.after.val = xs ++ p::ys)
    (fresh : p ∉ xs) (earlier : ∀ e ∈ (selected g r).children p, e.part ∈ xs)
    (before : Recorded g (selected g r) (.Expr i) t xs m)
    (collect : Relevant g p → ∀ k a z,
      ((∃ j, p = .Body j) ∧ admission.regions.Regions.union t g s links p m = .ok (k,a,z) ∨
       (∀ j, p ≠ .Body j) ∧ admission.regions.Regions.below t g s links p m = .ok (k,a,z)) →
      Collected g (selected g r) (.Expr i) t p m k a z)
    (run : admission.regions.Regions.record t g s links p m = .ok (u,w)) :
    Recorded g (selected g r) (.Expr i) u (xs ++ [p]) w := by
  have room : xs.length < Usize.max := by
    have le : s.after.val.length ≤ Usize.max := by simp
    rw [order,List.length_append,List.length_cons] at le
    omega
  unfold admission.regions.Regions.record at run
  obtain ⟨⟨a,z,k⟩,choose,run⟩ := returned run
  have found : Collected g (selected g r) (.Expr i) t p m k a z := by
    cases p with
    | Body j =>
      obtain ⟨b,read,choose⟩ := returned choose
      have stored := (Admit.body_iff ..).mp read
      cases tag : b.module with
      | some id =>
        simp only [tag,core.option.Option.is_some,Option.isSome_some,↓reduceIte] at choose
        cases Result.ok_injective choose
        exact .zero before.storage (.refl _) (by simp [Relevant,rooted,HostRules.body,stored,tag])
      | none =>
        simp only [tag,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
          ↓reduceIte] at choose
        obtain ⟨⟨_,_,_⟩,call,choose⟩ := returned choose
        cases Result.ok_injective choose
        exact collect (by simp [Relevant,rooted,HostRules.body,stored,tag]) _ _ _ (.inl ⟨⟨_,rfl⟩,call⟩)
    | Level =>
      cases Result.ok_injective choose
      exact .zero before.storage (.refl _) (by simp [Relevant])
    | Expr | Rows | Patterns | Head =>
      obtain ⟨⟨_,_,_⟩,call,choose⟩ := returned choose
      cases Result.ok_injective choose
      exact collect (by simp [Relevant]) _ _ _ (.inr ⟨by simp,call⟩)
  obtain ⟨v,publish,valid⟩ := write (r := a) (by rw [found.same]; exact before.storage.ok)
    (p := p) (by rw [found.same]; exact before.storage.absent p fresh)
    (by rw [found.same]; exact lt_of_le_of_lt before.storage.size room) k z
  change save p a z k = .ok (u,w) at run
  cases Result.ok_injective (publish.symm.trans run)
  exact before.step fresh earlier found valid

end RustM4.SourceAdmission
