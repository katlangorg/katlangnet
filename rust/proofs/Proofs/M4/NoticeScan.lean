import Proofs.M4.NoticeBulk

/-! A refused row owns an ordered list of omitted positions. Shared
ranges may skip positions that the row's own bindings supply. If the
stored count is correct, the scan and its final bulk charge have the
same effect as reporting precisely those positions one at a time. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

abbrev Omissions := alloc.vec.Vec rewrite.forward.Omission
abbrev Issues := alloc.vec.Vec rewrite.forward.Fault

inductive Positions (s : scope.Scopes) (os : Omissions) (owner : graph.Instance) (last : Usize) :
    Usize → List Usize → Prop where
  | stop {i : Usize} : ¬ i < last → Positions s os owner last i []
  | skip {i rest} : i < last →
    (∀ c : rewrite.Rewrites, c.omissions = os →
      rewrite.forward.Rewrites.omission c s owner i = .ok none) →
    Positions s os owner last (core.num.Usize.saturating_add i 1#usize) rest →
    Positions s os owner last i rest
  | hit {i rest x} : i < last →
    (∀ c : rewrite.Rewrites, c.omissions = os →
      rewrite.forward.Rewrites.omission c s owner i = .ok (some x)) →
    Positions s os owner last (core.num.Usize.saturating_add i 1#usize) rest →
    Positions s os owner last i (i::rest)

def Census (s : scope.Scopes) (issues : Issues) (os : Omissions) : Prop :=
  ∀ (j : Usize) f, issues.val[j.val]? = some f →
    ∀ d miss, f.problem = .Unsupplied d miss →
    ∃ xs, Positions s os f.owner miss.end miss.first xs ∧ xs.length = miss.count.val

def scan (r : Bag) (c : rewrite.Rewrites) (s : scope.Scopes)
    (site : Option graph.Site) (j : Usize) (owner : graph.Instance) (last left i : Usize) :=
  reports.formation.Reports.forwards_loop r c.applications c.complete c.stopped c.issues c.omissions
    c.ordinary c.lifted c.arranged c.calls c.bundles s site j owner last left i

private theorem current {c : rewrite.Rewrites} {s : scope.Scopes} {r : Bag}
    {site j owner last left i t k} (lifted :
      scan r c s site j owner last left i = .ok (t,k))
    (halt : ¬ left > 0#usize ∨ ¬ alloc.vec.Vec.len r.prefix < r.available) :
    r = t ∧ left = k := by
  rw [scan,reports.formation.Reports.forwards_loop] at lifted
  split at lifted
  · have full := halt.resolve_left (by exact fun no => no (by assumption))
    split at lifted
    · simp [full] at lifted
      exact lifted
    exact Prod.mk.inj (Result.ok_injective lifted)
  exact Prod.mk.inj (Result.ok_injective lifted)

set_option maxHeartbeats 600000 in
theorem scanned {c : rewrite.Rewrites} {s : scope.Scopes} {r : Bag}
    {site j owner last left i t k xs} (ps : Positions s c.omissions owner last i xs)
    (size : xs.length = left.val)
    (run : scan r c s site j owner last left i = .ok (t,k)) :
    Writes r (finish t k) (xs.map (notice site j)) := by
  induction ps generalizing r left with
  | stop ended =>
    have zero : ¬ left > 0#usize := by simp [UScalar.lt_equiv,← size]
    obtain ⟨rfl,rfl⟩ := current run (.inl zero)
    rw [finish,ite_eq_right zero]
    exact .keep rfl
  | skip lt atI _ ih =>
    by_cases more : left > 0#usize
    · by_cases room : alloc.vec.Vec.len r.prefix < r.available
      · rw [scan,reports.formation.Reports.forwards_loop] at run
        simp only [more,lt,room,↓reduceIte,atI c rfl,bind_ok,core.option.Option.is_some,
          Option.isSome_none,Bool.false_eq_true,lift,uncurry_apply_pair] at run
        exact ih size run
      obtain ⟨rfl,rfl⟩ := current run (.inr room)
      exact compressed _ _ _ _ _ room size
    obtain ⟨rfl,rfl⟩ := current run (.inl more)
    rw [finish,ite_eq_right more]
    have zero := List.eq_nil_of_length_eq_zero (size.trans (by simp [UScalar.lt_equiv] at more; omega))
    subst_vars
    exact .keep rfl
  | @hit i rest x lt atI _ ih =>
    have more : left > 0#usize := by simp [UScalar.lt_equiv,← size]
    by_cases room : alloc.vec.Vec.len r.prefix < r.available
    · rw [scan,reports.formation.Reports.forwards_loop] at run
      simp only [more,lt,room,↓reduceIte,atI c rfl,bind_ok,core.option.Option.is_some,
        Option.isSome_some,lift] at run
      obtain ⟨⟨mid,n⟩,raised,run⟩ := returned run
      obtain ⟨u,issue,raised⟩ := returned raised
      cases Result.ok_injective raised
      simp only [uncurry_apply_pair] at run
      have step : Writes r mid [notice site j i] := .add (notice site j i) issue
      exact step.thenDo (ih (left := core.num.Usize.saturating_sub left 1#usize)
        (by simp [RustM3.sub_val,← size]) run)
    obtain ⟨rfl,rfl⟩ := current run (.inr room)
    exact compressed _ _ _ _ _ room size

end RustM4.Reporting.Forward
