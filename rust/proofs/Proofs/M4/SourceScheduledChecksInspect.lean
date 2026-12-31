import Proofs.M4.SourceScheduledChecksJudge

/-! The last call checks the exposed program and then reports each read that
the check denied. The reports always return. So only the check itself is
left, together with the fact that it denies stored reads. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

/-- The state whose reads the last call checks. -/
structure Exposed (l : Loaded) (a b : Analysis) (d : materialization.Deferred) (g : graph.Graph)
    (s : scope.Scopes) (r : reports.Reports) (e : exposure.Exposure) (m : budget.Meter)
    (i : graph.Instance) : Prop extends Judged l a b d g s r where
  derived : exposure.derive g s b.facts b.map b.root true b.meter = .ok (e,m)
  whole : e.complete = true
  clean : r.errors = 0#usize
  finished : b.selection.finished = true
  entry : b.root = some i

/-- The check of the exposed program returns, and it denies stored reads. -/
def Checking : Prop :=
  ∀ l a b d g s r e m i, Exposed l a b d g s r e m i →
    ∃ xs u, exposure.checks.Exposure.check e g {scopes := s, facts := b.facts, map := b.map}
        b.selection i m = .ok (xs,u) ∧
      ∀ x ∈ xs.val, x.read.val < g.nodes.val.length

private theorem denials_loop {g : graph.Graph} :
    ∀ (xs : List exposure.checks.Denied) it r, Rest it xs →
      (∀ x ∈ xs, x.read.val < g.nodes.val.length) →
        reports.Reports.denials_loop it r g ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r rest _
    rw [reports.Reports.denials_loop.eq_def,exhausted rest,bind_ok]
    quick
  | cons x xs ih =>
    intro it r rest low
    obtain ⟨jt,get,later⟩ := more rest
    rw [reports.Reports.denials_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    have read := (Admit.expr_iff ..).mpr
      (List.getElem?_eq_getElem (low x List.mem_cons_self))
    rw [read,bind_ok]
    go error_runs _ _ _ _ as r1 _
    exact ih jt r1 later fun y hit => low y (List.mem_cons_of_mem _ hit)

private theorem denials_runs {g : graph.Graph} (r : reports.Reports)
    (xs : Slice exposure.checks.Denied) (low : ∀ x ∈ xs.val, x.read.val < g.nodes.val.length) :
    reports.Reports.denials r g xs ⦃ _ => True ⦄ := by
  unfold reports.Reports.denials
  rw [show core.slice.Slice.iter xs = .ok ⟨xs,0⟩ from rfl,bind_ok]
  exact denials_loop xs.val _ r (rest_start xs) low

private theorem reportable_runs (x : Option budget.Stop) :
    ∃ flag, reportable x = .ok flag := by
  unfold reportable
  cases x with
  | none =>
    simp only [bind_ok]
    exact ⟨_,rfl⟩
  | some x =>
    cases x <;> (simp only [bind_ok]; exact ⟨_,rfl⟩)

/-- The check is all that is left of the last call. -/
theorem inspecting (check : Checking) : Inspecting := by
  intro l a b d g s r h e m run whole clean finished i root
  obtain ⟨xs,u,walked,low⟩ := check l a b d g s r e m i
    ⟨h,run,whole,clean,finished,root⟩
  obtain ⟨flag,asked⟩ := reportable_runs u.failure
  unfold check_reads
  simp only [exposed]
  rw [walked,bind_ok,uncurry_apply_pair,asked,bind_ok]
  cases flag with
  | false => exact ⟨_,rfl⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨w,told,_⟩ := finishes (denials_runs (g := g) r (alloc.vec.Vec.deref xs)
      (by simpa using low))
    simp only [told,bind_ok]
    exact ⟨_,rfl⟩

end RustM4.Configured.SourceScheduledChecks
