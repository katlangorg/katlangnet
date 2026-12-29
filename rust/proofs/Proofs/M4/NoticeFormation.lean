import Proofs.M4.NoticeSelection
import Proofs.M4.NoticeScan

/-! Report writes during forwarding, formula lifting, marking and the
traversal of the selected rewrite plan. -/

namespace RustM4.Reporting.Pass

open Aeneas.Std katlang_kernel Access.Root

open Forward (Census)

theorem forwards (self : Bag) (changes : rewrite.Rewrites) (s : scope.Scopes)
    (site : Option graph.Site) (j : Usize) (valid : Census s changes.issues changes.omissions) :
    Preserves self (reports.formation.Reports.forwards self changes s site j) := by
  intro t run
  rw [reports.formation.Reports.forwards,RustM4.fetch,RustM2.deref_val,bind_ok] at run
  cases hit : changes.issues.val[j.val]? with
  | none =>
    rw [hit] at run
    cases Result.ok_injective run
    exact .refl _
  | some fault =>
    rw [hit] at run
    cases eq : fault.problem with
    | Family =>
      simp only [eq] at run
      exact error _ _ _ _ t run
    | Unsupplied demand miss =>
      obtain ⟨xs,ps,count⟩ := valid j fault hit demand miss eq
      simp only [eq] at run
      obtain ⟨⟨mid,left⟩,loop,run⟩ := returned run
      have all := Forward.scanned (r := self) (site := site) (j := j) (c := changes) ps count loop
      have done : Forward.finish mid left = t := by
        simp only [uncurry_apply_pair] at run
        by_cases more : left > 0#usize
        · rw [ite_eq_left more] at run
          simp only [lift,bind_ok] at run
          rw [Forward.finish,ite_eq_left more]
          exact Result.ok_injective run
        rw [Forward.finish,ite_eq_right more]
        rw [ite_eq_right more] at run
        exact Result.ok_injective run
      rw [done] at all
      exact ⟨_,all⟩

theorem lifting (self : Bag) (pass : reports.formation.Formation) (n : graph.Node)
    (valid : Census pass.refs.scopes pass.changes.issues pass.changes.omissions) :
    Preserves self (reports.formation.Reports.lifting self pass n) := by
  unfold reports.formation.Reports.lifting
  repeat' first | (apply forwards; exact valid) | notice_step

theorem slot : ∀ self pass n,
    Preserves self (reports.formation.Reports.slot self pass n) := by
  intro self pass n
  unfold reports.formation.Reports.slot
  repeat' notice_step

theorem marked : ∀ self g choices s id,
    Preserves self (reports.formation.Reports.marked self g choices s id) := by
  intro self g choices s id
  unfold reports.formation.Reports.marked
  repeat' notice_step

theorem signature : ∀ self g choices id,
    Preserves self (reports.formation.Reports.signature_shape self g choices id) := by
  intro self g choices id
  unfold reports.formation.Reports.signature_shape
  repeat' notice_step

theorem clause : ∀ self g s choices body,
    Preserves self (reports.formation.Reports.clause self g s choices body) := by
  intro self g s choices body
  unfold reports.formation.Reports.clause
  repeat' first | apply refusals | notice_step

set_option maxHeartbeats 650000 in
theorem handle (pass : reports.formation.Formation) (event : completion.Event) (self : Bag)
    (valid : Census pass.refs.scopes pass.changes.issues pass.changes.omissions) :
    Preserves self (reports.formation.Formation.handle pass event self) := by
  cases event <;> unfold reports.formation.Formation.handle
  · apply sequence (imported _ _ _ _)
    intro r
    exact clause r _ _ _ _
  · repeat' first | (exact signature _ _ _ _) | notice_step
  · exact lifting _ _ _ valid
  · exact slot _ _ _
  · repeat' first | (exact marked _ _ _ _ _) | notice_step

set_option maxHeartbeats 1200000 in
theorem rewriteLoop (map g choices s v b o v1 v2 i i1 t c v3 facts first)
    (valid : Census s v1 v2) : ∀ self progress walk,
    Preserves self (reports.formation.Reports.rewrite_loop1 map self g choices s v b o v1 v2 i i1 t c v3 facts first progress walk) := by
  apply reports.formation.Reports.rewrite_loop1.fixpoint_induct map g choices s v b o v1 v2 i i1 t c v3 facts first
    (motive := fun loop => ∀ self progress walk, Preserves self (loop self progress walk))
  · frame_admissible
  intro loop ih self progress walk
  dsimp only
  repeat' first | apply ih | (apply handle; exact valid) | apply imported | notice_step

theorem rewrite (self g choices s) (changes : rewrite.Rewrites) (f map)
    (valid : Census s changes.issues changes.omissions) :
    Preserves self (reports.formation.Reports.rewrite self g choices s changes f map) := by
  unfold reports.formation.Reports.rewrite
  repeat' first | (apply rewriteLoop; exact valid) | notice_step

end RustM4.Reporting.Pass
