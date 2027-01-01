import Proofs.M4.SourceFinalPlansSeal
import Proofs.M4.HostMeter

/-! What follows the seal changes no role, no callee, no answer and no
region. So the plans and the stored references that the seal leaves keep
their meaning in every later selection and graph with the same lists. -/

namespace RustM4.Configured.SourceFinalPlans

open Aeneas.Std katlang_kernel RustM2
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

variable {c d e : signature.Selection} {g h : graph.Graph} {s : scope.Scopes}
  {f : «structure».Facts} {t : overlay.Map} {m u : budget.Meter}

/-- Two selections that give each equation and each use the same meaning. -/
structure Alike (c d : signature.Selection) : Prop where
  equations : d.system.equations = c.system.equations
  signatures : d.system.signatures = c.system.signatures
  answers : d.answers = c.answers
  ranges : d.ranges = c.ranges
  interrupted : d.interrupted = c.interrupted
  uses : d.system.uses.val.map (fun u => (u.role,u.callee)) =
    c.system.uses.val.map fun u => (u.role,u.callee)

namespace Alike

theorem refl (c : signature.Selection) : Alike c c := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem trans (x : Alike c d) (y : Alike d e) : Alike c e :=
  ⟨y.equations.trans x.equations,y.signatures.trans x.signatures,y.answers.trans x.answers,
    y.ranges.trans x.ranges,y.interrupted.trans x.interrupted,y.uses.trans x.uses⟩

private theorem use (a : Alike c d) (n : graph.Node) :
    (d.system.uses.val[n.val]?).map (fun u => (u.role,u.callee)) =
      (c.system.uses.val[n.val]?).map fun u => (u.role,u.callee) := by
  simpa using congrArg (fun v => v[n.val]?) a.uses

private theorem answer (a : Alike c d) : Lifting.answer d = Lifting.answer c := by
  funext k
  simp only [Lifting.answer,a.answers]

private theorem opened (a : Alike c d) : Lifting.opened d = Lifting.opened c := by
  funext k
  simp only [Lifting.opened,a.answer]

theorem enabled (a : Alike c d) : Lifting.enabled d = Lifting.enabled c := by
  funext r
  cases r <;> simp only [Lifting.enabled,a.opened]

private theorem active (a : Alike c d) : Lifting.active d = Lifting.active c := by
  funext r
  simp only [Lifting.active,a.opened]

theorem contract (a : Alike c d) : Lifting.contract d = Lifting.contract c := by
  have head : Lifting.head d = Lifting.head c := by
    funext x
    unfold Lifting.head
    rw [a.answer]
  funext i
  simp only [Lifting.contract,a.signatures,head]

theorem blocked (a : Alike c d) : Lifting.blocked d = Lifting.blocked c := by
  funext i
  simp only [Lifting.blocked,a.ranges,a.interrupted]

theorem bound (a : Alike c d) (lists : h.patterns = g.patterns) {n : graph.Node}
    (old : Lifting.Bound c g n) : Lifting.Bound d h n := by
  obtain ⟨u,read,safe⟩ := old
  have same := a.use n
  rw [read] at same
  cases next : d.system.uses.val[n.val]? with
  | none => rw [next] at same; cases same
  | some v =>
    rw [next] at same
    obtain ⟨role,callee⟩ := Prod.mk.inj (Option.some.inj same)
    refine ⟨v,next,fun i hi on => ?_⟩
    rw [a.signatures,a.contract,lists]
    exact safe i (callee.symm.trans hi) (by rw [← a.enabled,← role]; exact on)

theorem requested (a : Alike c d) (lists : h.patterns = g.patterns) (n : graph.Node) :
    Lifting.requested d h n = Lifting.requested c g n := by
  have same := a.use n
  unfold Lifting.requested
  rw [a.enabled,a.contract,lists]
  cases one : c.system.uses.val[n.val]? <;> cases two : d.system.uses.val[n.val]? <;>
    rw [one,two] at same
  · cases same
  · cases same
  · obtain ⟨role,callee⟩ := Prod.mk.inj (Option.some.inj same)
    simp only [Option.bind_eq_bind,Option.bind_some,role,callee]

theorem targets (a : Alike c d) (lists : h.patterns = g.patterns) : ∀ rs seen,
    Lifting.targets d h rs seen = Lifting.targets c g rs seen
  | [],_ => rfl
  | r :: rs,seen => by
    simp only [Lifting.targets,a.active,a.requested lists,a.targets lists rs]

theorem plans (a : Alike c d) (lists : h.patterns = g.patterns) {es answers ps}
    (old : Lifting.Plans c g s es answers ps) : Lifting.Plans d h s es answers ps := by
  induction old with
  | empty => exact .empty
  | step parameters demands _ ih =>
    refine .step ?_ (demands.trans (a.targets lists _ _).symm) ih
    cases parameters with
    | absent => exact .absent
    | answer level => rw [← a.blocked]; exact .answer level

theorem ready (a : Alike c d) (lists : h.patterns = g.patterns) (old : Lifting.Ready c g s)
    (fit : d.plans.val.length ≤ d.system.equations.val.length) : Lifting.Ready d h s := by
  have size : d.system.uses.val.length = c.system.uses.val.length := by
    simpa using congrArg List.length a.uses
  refine ⟨fit,fun n low => a.bound lists (old.uses n (size ▸ low)),?_,?_,?_⟩
  · rw [a.equations]
    exact fun e he r hr => a.bound lists (old.reads e he r hr)
  · rw [a.answers,a.equations]
    exact old.size
  · rw [a.equations]
    exact old.located

end Alike

/-- The plans have one entry for each equation. -/
theorem plans_size {es answers ps} (built : Lifting.Plans c g s es answers ps) :
    ps.length = es.length := by
  induction built with
  | empty => rfl
  | step _ _ _ ih => simp only [List.length_cons,ih]

private theorem marked_same {i us vs} (built : Lifting.Marked c g i us vs) :
    vs.map (fun u => (u.role,u.callee)) = us.map fun u => (u.role,u.callee) := by
  induction built with
  | endAt => rfl
  | next _ ih => simp only [List.map_cons,ih]

/-- The seal writes plans and demands. -/
theorem sealed_alike (built : Lifting.Prepared c d g s) (start : s.start = 0#usize) : Alike c d := by
  obtain ⟨_,frame,vs,uses,marked⟩ := built
  have zero : s.start.val = 0 := by rw [start]; rfl
  rw [zero] at uses marked
  refine ⟨by rw [frame],by rw [frame],by rw [frame],by rw [frame],by rw [frame],?_⟩
  rw [uses]
  exact marked_same marked

/-- The markers write one flag. -/
theorem flagged_alike (flags : SourceSealing.Flagged c d) : Alike c d := by
  obtain ⟨frame,uses⟩ := flags
  refine ⟨by rw [frame],by rw [frame],by rw [frame],by rw [frame],by rw [frame],?_⟩
  have same := congrArg (List.map fun u : signature.Use => (u.role,u.callee)) uses
  rw [List.map_map,List.map_map] at same
  exact same

/-- A stopped meter stays stopped while the markers are written. -/
theorem marked_clean (run : signature.roles.markers.Selection.marked c g s f t m = .ok (d,u))
    (clean : u.failure = none) : m.failure = none := by
  unfold signature.roles.markers.Selection.marked at run
  obtain ⟨n,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨b,m1⟩,pay,run⟩ := returned run
    obtain ⟨_,_,same,more,_,granted⟩ := HostRules.charged m n
    cases Result.ok_injective (same.symm.trans pay)
    simp only [uncurry_apply_pair] at run
    split at run
    · exact more.clean (granted.mp ‹_›)
    · cases Result.ok_injective run
      exact more.clean clean
  · cases Result.ok_injective run
    exact clean

private theorem arrange_loop_same (t c g s) : ∀ m a n w,
    Returns (fun x => x.1 = c) (signature.bundles.Selection.arrange_loop t c g s m a n w) := by
  apply signature.bundles.Selection.arrange_loop.fixpoint_induct t c g s
    (motive := fun loop => ∀ m a n w, Returns (fun x => x.1 = c) (loop m a n w))
  · frame_admissible
  · intro loop ih m a n w v run
    obtain ⟨⟨o,w1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some event =>
      obtain ⟨⟨b,m1⟩,_,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      · cases event with
        | Visit i n =>
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨_,_,run⟩ := returned run
          split at run
          · exact ih _ _ _ _ v run
          · obtain ⟨use,_,run⟩ := returned run
            cases asked : use.demand with
            | none => rw [asked] at run; exact ih _ _ _ _ v run
            | some q =>
              rw [asked] at run
              obtain ⟨⟨_,_⟩,_,run⟩ := returned run
              simp only [uncurry_apply_pair] at run
              split at run
              · obtain ⟨o,_,run⟩ := returned run
                cases o with
                | none => exact ih _ _ _ _ v run
                | some p =>
                  obtain ⟨_,_,run⟩ := returned run
                  exact ih _ _ _ _ v run
              · exact ih _ _ _ _ v run
        | _ => exact ih _ _ _ _ v run
      · exact ih _ _ _ _ v run

/-- The layouts change no other part of the selection. -/
theorem arrange_same (run : signature.bundles.Selection.arrange c g s t m = .ok (d,u)) :
    d = {c with bundles := d.bundles} := by
  unfold signature.bundles.Selection.arrange at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨c1,m1,b⟩,loop,run⟩ := returned run
  have same : c1 = c := arrange_loop_same _ _ _ _ _ _ _ _ _ loop
  cases Result.ok_injective run
  rw [same]

end RustM4.Configured.SourceFinalPlans
