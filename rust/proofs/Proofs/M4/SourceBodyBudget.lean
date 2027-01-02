import Proofs.M4.SourcePublicationBound
import Proofs.M4.SourceBodyPrefix
import Proofs.M4.SourcePrefixPrice

/-! A reserve for publications outside the paid visits. No publication
debits storage. Reserve both possible rows at each remaining site, and
charge the observed growth of the prefix to the actual storage meter. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2 AliasTrace SourceScheduledReadings
open RustM4.Applied (State Prefix Visits)

variable {a b z : State} {env : scope.Scopes} {sel : signature.Selection}
  {i : graph.Instance} {l : scope.Level} {ns : List graph.Node} {sites later : Nat}

def Remaining (a : State) (sites : Nat) : Prop :=
  a.meter.storage.val ≤ a.meter.max_storage.val ∧
  extent a.program + (a.meter.max_storage.val - a.meter.storage.val) +
    2 * sites ≤ 692060160

theorem Remaining.reserve (h : Remaining a sites) : Reserve a :=
  ⟨h.1,by have := h.2; omega⟩

theorem Remaining.next (h : Remaining a sites) (age : Aged a.meter z.meter)
    (low : extent z.program + a.meter.storage.val ≤
      extent a.program + z.meter.storage.val) : Remaining z sites := by
  have within := age.within h.1
  have paid := h.2
  have same := age.storage
  refine ⟨within,?_⟩
  rw [same]
  rw [same] at within
  omega

/-- At the start of rewriting the full allowance includes both the
detection publications and all future rewrite publications. -/
theorem source_reserve_start {initial visits detection : Nat}
    (small : initial ≤ 268435456) (calls : visits ≤ 33554432)
    (early : detection ≤ 33554432) (later : sites ≤ 33554432)
    (held : extent a.program ≤ initial + 3 * visits + 2 * detection)
    (fit : a.meter.storage.val ≤ a.meter.max_storage.val)
    (storage : a.meter.max_storage.val ≤ 16777216) : Remaining a sites := by
  have total := publications small calls early later storage le_rfl
  exact ⟨fit,by omega⟩

theorem source_visits_age (calls : Visits env sel i a ns z) : Aged a.meter z.meter := by
  induction calls with
  | empty => exact .refl _
  | next call _ ih => exact Aged.trans ((Limit.rewrite_Rewrites_occurrence ..).run _ call) ih

/-- Additional storage debits within a visit are permitted. -/
theorem source_paid_prefix (trace : Prefix env sel i a ns z) (start : Remaining a sites)
    (path : OnPath env sel i a ns) (clear : z.meter.failure = none) : Remaining z sites := by
  have cost := ((source_prefix_space trace start.reserve path).2 clear).2
  have age := source_visits_age (trace.complete clear).2
  exact start.next age cost

/-- The parameter edit does not manufacture an expression or a row.
The install loop itself only returns a rewrite log and a meter. -/
theorem source_install_extent (run : rewrite.Rewrites.install a.log a.program sel i a.meter =
    .ok (b.log,b.program,b.meter)) :
    (extent b.program = extent a.program ∧ b.program.patterns = a.program.patterns) ∧
      Aged a.meter b.meter := by
  refine ⟨?_,(Limit.rewrite_Rewrites_install ..).run _ run⟩
  suffices same : ∀ z h t, rewrite.Rewrites.install a.log a.program sel i a.meter =
      .ok (z,h,t) → extent h = extent a.program ∧ h.patterns = a.program.patterns from
    same _ _ _ run
  intro z h t call
  unfold rewrite.Rewrites.install at call
  obtain ⟨key,_,call⟩ := returned call
  cases key with
  | none => cases Result.ok_injective call; exact ⟨rfl,rfl⟩
  | some =>
    simp only [fetch,deref_val,bind_ok] at call
    split at call
    · cases Result.ok_injective call; exact ⟨rfl,rfl⟩
    obtain ⟨⟨owner,back⟩,edit,call⟩ := returned call
    have keep : ∀ x, extent (back x) = extent a.program ∧
        (back x).patterns = a.program.patterns := by
      intro x
      rw [graph.Graph.edit] at edit
      obtain ⟨⟨_,_⟩,_,edit⟩ := returned edit
      obtain ⟨⟨o,_⟩,_,edit⟩ := returned edit
      cases o with
      | none => simp at edit
      | some =>
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective edit)
        exact ⟨rfl,rfl⟩
    simp only [uncurry_apply_pair] at call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      cases Result.ok_injective call
      exact keep _
    cases Result.ok_injective call
    exact keep _

def Orders (s : signature.Selection) (i : graph.Instance) : List graph.Node :=
  match s.system.rows.val[i.val]? with
  | none => []
  | some xs => xs.val.reverse

/-- In each branch the holders run after the occurrence prefix and the
owner is published last. The order can be absent, present but empty,
or interrupted at any visit. -/
theorem source_body_trail (level : scope.Scopes.level env i = .ok l)
    (run : rewrite.Rewrites.body a.log a.program a.map env sel i a.meter =
      .ok (z.log,z.program,z.map,z.meter)) :
    ∃ r h t log g cost, rewrite.Rewrites.install a.log a.program sel i a.meter = .ok (r,h,t) ∧
      (t.failure = none → log = r) ∧
      Prefix env sel i ⟨h,a.map,t,log⟩ (Orders sel i) {z with program := g} ∧
      Publication g z.program cost ∧ cost ≤ 2 * (l.written.val.length + 1) ∧
      extent z.program = extent g + cost ∧ z.program.patterns = g.patterns := by
  unfold Orders
  cases order : sel.system.rows.val[i.val]? with
  | some xs =>
    obtain ⟨r,h,t,log,g,k,f,it,install,begun,visited,found,pending,holders,pub⟩ :=
      Applied.body_prefix (a := a) (z := z) order run
    cases Result.ok_injective (found.symm.trans level)
    obtain ⟨cost,ok⟩ := source_level_return pending (.present holders) pub
    refine ⟨r,h,t,log,g,cost,install,?_,visited,ok⟩
    intro clear
    simp only [core.option.Option.is_some,clear] at begun
    exact (Result.ok_injective begun).symm
  | none =>
    rw [rewrite.Rewrites.body] at run
    obtain ⟨⟨r,h,t⟩,install,run⟩ := returned run
    simp only [uncurry_apply_pair,fetch,deref_val,order,bind_ok,level] at run
    obtain ⟨it,start,run⟩ := returned run
    obtain ⟨k,holders,run⟩ := returned run
    obtain ⟨last,pub,run⟩ := returned run
    have pending : Rest it l.written.val := by
      unfold core.slice.Slice.iter at start
      cases Result.ok_injective start
      simpa only [deref_val] using rest_start l.written.deref
    have done := Result.ok_injective run
    simp only [Prod.mk.injEq] at done
    obtain ⟨er,eg,em,et⟩ := done
    subst r last t
    obtain ⟨cost,ok⟩ := source_level_return pending (.absent holders) pub
    exact ⟨_,h,_,_,h,cost,install,fun _ => rfl,by rw [em]; exact .empty,ok⟩

end RustM4.Configured.SourceGraphRoom
