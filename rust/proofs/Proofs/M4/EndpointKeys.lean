import Proofs.M4.FactEdits

/-! Whole-algorithm transport updates names, extent, link,
endpoint and surface in place. Include the route back to the
same body and the unresolved endpoint. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {base f t : «structure».Facts} {bound : Nat}

theorem Kept.endpoint {g i n e} (h : Kept base f bound)
    (run : queries.Facts.set_endpoint f g i n e = .ok t) : Kept base t bound := by
  unfold queries.Facts.set_endpoint at run
  obtain ⟨⟨x,_⟩,step,run⟩ := returned run
  have indexed : Kept base x bound := by
    cases e <;> try (cases Result.ok_injective step; exact h)
    obtain ⟨_,check,step⟩ := returned step
    cases Result.ok_injective step
    split at check
    · obtain ⟨_,_,check⟩ := returned check
      obtain ⟨⟨_,_⟩,write,check⟩ := returned check
      cases Result.ok_injective check
      exact h.put write _ (by rfl)
    cases Result.ok_injective check
    exact h
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact indexed.put write _ (by rfl)

set_option maxHeartbeats 1400000 in
theorem Kept.transport {g i b c r} (h : Kept base f bound)
    (run : queries.Facts.transport f g i b c = .ok (t,r)) : Kept base t bound := by
  rw [queries.Facts.transport] at run
  obtain ⟨a,_,run⟩ := returned run
  cases eq : a.row <;> simp only [eq] at run
  case none => cases Result.ok_injective run; exact h
  case some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨x,_⟩,extent,run⟩ := returned run
    have hx : Kept base x bound := by
      split at extent
      · obtain ⟨⟨_,_⟩,_,extent⟩ := returned extent
        obtain ⟨_,_,extent⟩ := returned extent
        split at extent
        · cases Result.ok_injective extent; exact h
        obtain ⟨⟨_,_⟩,write,extent⟩ := returned extent
        cases Result.ok_injective extent
        exact h.put write _ (by rfl)
      cases Result.ok_injective extent; exact h
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨y,_⟩,link,run⟩ := returned run
    have hy : Kept base y bound := by
      split at link
      · obtain ⟨_,_,link⟩ := returned link
        obtain ⟨_,_,link⟩ := returned link
        split at link
        · cases Result.ok_injective link; exact hx
        obtain ⟨⟨_,_⟩,write,link⟩ := returned link
        cases Result.ok_injective link
        exact hx.put write _ (by rfl)
      cases Result.ok_injective link; exact hx
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨z,_⟩,last,run⟩ := returned run
    have hz : Kept base z bound := by
      split at last
      · obtain ⟨⟨_,_⟩,_,last⟩ := returned last
        obtain ⟨_,_,last⟩ := returned last
        split at last
        · cases Result.ok_injective last; exact hy
        obtain ⟨_,write,last⟩ := returned last
        cases Result.ok_injective last
        exact hy.endpoint write
      cases Result.ok_injective last; exact hy
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact hz
      obtain ⟨⟨_,_⟩,write,run⟩ := returned run
      cases Result.ok_injective run
      exact hz.put write _ (by rfl)
    cases Result.ok_injective run; exact hz

theorem Keys.endpoint {g i n e} (h : Keys f bound)
    (run : queries.Facts.set_endpoint f g i n e = .ok t) : Keys t bound :=
  (h.start.endpoint run).toKeys

theorem Keys.transport {g i b c r} (h : Keys f bound)
    (run : queries.Facts.transport f g i b c = .ok (t,r)) : Keys t bound :=
  (h.start.transport run).toKeys

end RustM4.Lookup.Census
