import Proofs.M4.SourceRunsSupport

/-! The two completion obligations use the very same support programs.
The kernel runs for size one discharge that size in every family and
both declaration orders. Name the remaining ranges explicitly. -/

namespace RustM4.SourceRuns

open Aeneas.Std katlang_kernel

/-- The progress and history clauses differ only in entry point. -/
theorem support_entry_points : Configured.Supports ↔
    ∀ text keep errors links, Required.SupportCase text keep errors links →
      Decides text keep errors links := by
  constructor
  · intro support text keep errors links family cap profile room
    obtain ⟨t,a,source,run,verdict⟩ := support text keep errors links family cap profile room
    let blank : Slice prelude.Operation := Array.to_slice (Aeneas.Std.Array.empty prelude.Operation)
    exact ⟨t,blank,a,source,rfl,(Configured.standard t cap profile (ops := blank) rfl).symm.trans run,
      verdict⟩
  intro support text keep errors links family
  exact (support text keep errors links family).analyze

/-- All sizes after the first. Keep both cycle choices and both
declaration orders, including the additional last-reader cases. -/
def Larger : Prop :=
  (∀ n, 2 ≤ n → n ≤ 40 → ∀ keep reverse,
    Decides (Required.fixedLinks n keep reverse) keep (n + 6) (n + 2)) ∧
  (∀ n, 2 ≤ n → n ≤ 30 → ∀ reverse,
    Decides (Required.settledGroups n reverse) false (5 * n) (2 * n)) ∧
  (∀ n, 2 ≤ n → n ≤ 40 → ∀ keep reverse,
    Decides (Required.lateGuards n keep false reverse) keep (n + 8) (n + 3)) ∧
  (∀ n, 2 ≤ n → n ≤ 40 → ∀ reverse,
    Decides (Required.lateGuards n true true reverse) true (n + 8) (n + 3)) ∧
  (∀ n, 2 ≤ n → n ≤ 30 → ∀ allGroups reverse,
    Decides (Required.passiveReaders n allGroups reverse) false (5 * n) (2 * n))

/-- Removing the sixteen size-one runs leaves precisely these ranges. -/
theorem support_ranges : Configured.Supports ↔ Larger := by
  rw [support_entry_points]
  constructor
  · intro all
    exact ⟨fun _ lo hi k r => all _ _ _ _ (.links (by omega) hi k r),
      fun _ lo hi r => all _ _ _ _ (.groups (by omega) hi r),
      fun _ lo hi k r => all _ _ _ _ (.counterfactual (by omega) hi k r),
      fun _ lo hi r => all _ _ _ _ (.lastRead (by omega) hi r),
      fun _ lo hi g r => all _ _ _ _ (.tail (by omega) hi g r)⟩
  rintro ⟨links,groups,guards,last,tail⟩ text keep errors count family
  cases family with
  | @links n lo hi _ r =>
    by_cases h : n = 1
    · subst n; exact support_links _ r
    exact links n (by omega) hi _ r
  | @groups n lo hi r =>
    by_cases h : n = 1
    · subst n; exact support_groups r
    exact groups n (by omega) hi r
  | @counterfactual n lo hi _ r =>
    by_cases h : n = 1
    · subst n; exact support_counterfactual _ r
    exact guards n (by omega) hi _ r
  | @lastRead n lo hi r =>
    by_cases h : n = 1
    · subst n; exact support_last_read r
    exact last n (by omega) hi r
  | @tail n lo hi g r =>
    by_cases h : n = 1
    · subst n; exact support_tail g r
    exact tail n (by omega) hi g r

end RustM4.SourceRuns
