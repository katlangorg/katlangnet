import Proofs.M4.Selected
import Proofs.M4.SourceSealingFlags
import Proofs.M4.SourceSealingGrowth

/-! Read the seal backwards. Every access of a run that returned was in
bounds. A clean meter at the end shows that the loop reached the uses,
so each slot from the start of the unit has a resolved demand. No spare
storage is assumed. -/

namespace RustM4.Configured.SourceFinalPlans

open Aeneas.Std katlang_kernel RustM2 Lifting
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

variable {s t : signature.Selection} {g : graph.Graph} {env : scope.Scopes}
  {m u : budget.Meter}

/-- A use that was read is stored. -/
theorem usage_read {y : signature.System} {n : graph.Node} {x : signature.Use}
    (run : signature.System.usage y n = .ok x) : y.uses.val[n.val]? = some x := by
  simp only [signature.System.usage,fetch,deref_val,bind_ok] at run
  cases h : y.uses.val[n.val]? <;> simp [h] at run
  exact congrArg some run

/-- A demand that returned read the callee and the list it names. -/
private theorem demand_bound {n : graph.Node} {d}
    (run : signature.seal.Selection.demand s g n = .ok d) : Bound s g n := by
  unfold signature.seal.Selection.demand at run
  obtain ⟨x,use,run⟩ := returned run
  obtain ⟨b,value,run⟩ := returned run
  refine ⟨x,usage_read use,fun c callee on => ?_⟩
  rw [role,on] at value
  cases Result.ok_injective value
  simp only [ite_true,callee] at run
  obtain ⟨o,found,run⟩ := returned run
  have low : c.val < s.system.signatures.val.length := by
    unfold signature.seal.Selection.contract at found
    obtain ⟨_,ask,_⟩ := returned found
    by_contra high
    have none := List.getElem?_eq_none (Nat.le_of_not_lt high)
    simp [signature.System.signature,fetch,none] at ask
  refine ⟨low,fun p head => ?_⟩
  rw [Lifting.callee low] at found
  cases Result.ok_injective found
  rw [head] at run
  obtain ⟨_,ask,_⟩ := returned run
  unfold signature.shapes.requires at ask
  obtain ⟨_,items,_⟩ := returned ask
  by_contra high
  have none := List.getElem?_eq_none (Nat.le_of_not_lt high)
  simp [graph.Graph.items,fetch,none] at items

/-- Each use from the starting index was read. -/
private theorem uses_read (g : graph.Graph) : ∀ (s : signature.Selection) (i : Usize),
    Returns (fun _ => ∀ j : graph.Node, i.val ≤ j.val → j.val < s.system.uses.val.length → Bound s g j)
      (signature.seal.Selection.seal_uses_loop s g i) := by
  apply signature.seal.Selection.seal_uses_loop.fixpoint_induct g
    (motive := fun loop => ∀ (s : signature.Selection) (i : Usize),
      Returns (fun _ => ∀ j : graph.Node, i.val ≤ j.val → j.val < s.system.uses.val.length → Bound s g j)
        (loop s i))
  · frame_admissible
  · intro loop ih s i v run
    dsimp only at run
    split at run
    · rename_i low
      obtain ⟨d,ask,run⟩ := returned run
      obtain ⟨⟨x,back⟩,here,run⟩ := returned run
      obtain ⟨read,rfl⟩ := SourceSealing.at_ran here
      obtain ⟨k,next,run⟩ := returned run
      cases Result.ok_injective next
      have rest := ih _ _ v run
      intro j after low'
      have index : i.val < s.system.uses.val.length := low
      have top := index.trans_le s.system.uses.property
      by_cases same : i.val = j.val
      · rw [← UScalar.eq_of_val_eq same]
        exact demand_bound ask
      obtain ⟨w,stored,proof⟩ := rest j
        (by rw [RustM3.add_val i 1#usize (by simp; omega)]; simp; omega)
        (by simpa [RustM3.write_val] using low')
      refine ⟨w,?_,proof⟩
      rw [← stored]
      simp [RustM3.write_val,List.getElem?_set_ne same]
    · rename_i high
      intro j after low
      exact absurd (after.trans_lt low) (by simpa using high)

/-- The result of a charge is its success flag. -/
private theorem paid {n : Usize} {b : Bool}
    (run : budget.Meter.allocate m n = .ok (b,u)) : b = u.failure.isNone := by
  simp only [budget.Meter.allocate,lift,bind_ok] at run
  split at run
  · cases h : m.failure <;>
      simp [budget.Meter.stop,h,core.option.Option.is_none] at run <;>
      obtain ⟨rfl,rfl⟩ := run <;> simp [h]
  · rw [bind_ok] at run
    cases Result.ok_injective run
    cases m.failure <;> rfl

/-- A clean end passed every entry and then visited the uses. -/
private theorem loop_read (s : signature.Selection) (g : graph.Graph) (env : scope.Scopes) :
    ∀ p (m : budget.Meter) i, Returns (fun x => x.2.failure = none →
      ∀ j : graph.Node, env.start.val ≤ j.val → j.val < s.system.uses.val.length → Bound s g j)
      (signature.seal.Selection.seal_loop s.finished s.system p s.forms s.bundles s.gates s.cycles
        s.answers s.refusals s.ranges s.rounds s.classifications s.interrupted g env m i) := by
  apply signature.seal.Selection.seal_loop.fixpoint_induct s.finished s.system s.forms s.bundles
    s.gates s.cycles s.answers s.refusals s.ranges s.rounds s.classifications s.interrupted g env
    (motive := fun loop => ∀ p (m : budget.Meter) i, Returns (fun x => x.2.failure = none →
      ∀ j : graph.Node, env.start.val ≤ j.val → j.val < s.system.uses.val.length → Bound s g j)
      (loop p m i))
  · frame_admissible
  · intro loop ih p m i v run clean
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none =>
      obtain ⟨z,uses,_⟩ := returned run
      unfold signature.seal.Selection.seal_uses at uses
      obtain ⟨_,go,_⟩ := returned uses
      exact uses_read g {s with plans := p} _ _ go
    | some a =>
      obtain ⟨e,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨x,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨b,w⟩,pay,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        exact ih _ _ _ v run clean
      · rename_i off
        cases Result.ok_injective run
        have flag := paid pay
        rw [clean] at flag
        exact absurd flag off

private theorem stable (p : Vec Plan) (rs : List signature.Read) (seen : List graph.Instance) :
    targets {s with plans := p} g rs seen = targets s g rs seen := by
  induction rs generalizing seen with
  | nil => rfl
  | cons r rs ih =>
    simp only [targets,ih]
    rfl

/-- The plans that the loop adds follow the equations and the answers. -/
private theorem built (valid : Ready s g env) {i : Usize} {eqs answers}
    (es : s.system.equations.val.drop i.val = eqs)
    (chosen : s.answers.val.drop i.val = answers)
    {p : Vec Plan}
    (run : signature.seal.Selection.seal_loop s.finished s.system p s.forms s.bundles
        s.gates s.cycles s.answers s.refusals s.ranges s.rounds s.classifications s.interrupted
        g env m i = .ok (t,u)) (clean : u.failure = none) :
    ∃ ps, t.plans.val = p.val ++ ps ∧ Plans s g env eqs answers ps ∧
      SealedFrom {s with plans := t.plans} t g env.start.val := by
  have length : eqs.length = answers.length := by simp [←es,←chosen,valid.size]
  induction eqs generalizing i p m answers with
  | nil =>
    have zero := List.eq_nil_of_length_eq_zero length.symm
    cases zero
    obtain ⟨z,uses,keep⟩ := uses_from (s := {s with plans := p}) (g := g) valid.uses env.start
    have endAt := List.getElem?_eq_none (List.drop_eq_nil_iff.mp chosen)
    rw [signature.seal.Selection.seal_loop] at run
    simp only [fetch,deref_val,endAt,bind_ok,uses] at run
    cases Result.ok_injective run
    have same : t.plans = p := congrArg signature.Selection.plans keep.1
    exact ⟨[],by simp [same],.empty,by rwa [same]⟩
  | cons e eqs ih =>
    cases answers with
    | nil => simp at length
    | cons a answers =>
      obtain ⟨read,rest⟩ := Lifting.advance s.system.equations es
      obtain ⟨answer,tail⟩ := Lifting.advance s.answers chosen
      obtain ⟨level,whereAt⟩ := valid.located _ (List.mem_of_getElem? read)
      have stored : signature.System.equation s.system i = .ok e := by
        simp [signature.System.equation,fetch,read]
      have owner : scope.Scopes.level env e.owner = .ok level := by
        simp [scope.Scopes.level,fetch,whereAt]
      have denial : signature.Selection.refused {s with plans := p} level.region =
          .ok (blocked s level.region) := refusal_range _ _
      rw [signature.seal.Selection.seal_loop] at run
      simp only [fetch,deref_val,answer,bind_ok,stored] at run
      obtain ⟨params,choice,run⟩ := returned run
      have choice : Parameters s env e a params := by
        cases a with
        | none => cases Result.ok_injective choice; exact .absent
        | some z =>
          simp only [owner,bind_ok,denial] at choice
          have eq : params = if blocked s level.region then e.own else z.patterns := by
            split at choice <;> cases Result.ok_injective choice <;> simp [*]
          rw [eq]
          exact .answer whereAt
      obtain ⟨d,get,list⟩ := plan (s := {s with plans := p}) (g := g) read
        (valid.reads _ (List.mem_of_getElem? read)) params
      rw [stable] at list
      rw [get,bind_ok] at run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨b,w⟩,pay,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨q,push,run⟩ := returned run
        obtain ⟨k,step,run⟩ := returned run
        cases Result.ok_injective step
        obtain ⟨ps,order,list',done⟩ := ih rest tail run (by simpa using length)
        exact ⟨⟨e.own,params,d⟩::ps,by rw [order,SourceSealing.push_ran push]; simp,
          .step choice list list',done⟩
      · rename_i off
        cases Result.ok_injective run
        have flag := paid pay
        rw [clean] at flag
        exact absurd flag off

/-- **The seal of a reached state.** A returned run with a clean meter
shows that its own state was ready, and what it wrote. -/
theorem sealed_ready (run : signature.seal.Selection.seal s g env m = .ok (t,u))
    (clean : u.failure = none) (start : env.start = 0#usize)
    (initial : s.plans.val.length ≤ s.system.equations.val.length)
    (sound : ∀ e ∈ s.system.equations.val, ∀ r ∈ e.reads.val, r.reference.val < s.system.uses.val.length)
    (size : s.answers.val.length = s.system.equations.val.length)
    (located : ∀ e ∈ s.system.equations.val, ∃ l, env.levels.val[e.owner.val]? = some l) :
    Ready s g env ∧ Prepared s t g env := by
  unfold signature.seal.Selection.seal at run
  dsimp only at run
  split at run
  · rename_i stopped
    cases Result.ok_injective run
    simp [core.option.Option.is_some,clean] at stopped
  have reads : Reads s g := fun i low => loop_read s g env _ _ _ _ run clean i (by simp [start]) low
  have valid : Ready s g env :=
    ⟨initial,reads,fun e he r hr => reads _ (sound e he r hr),size,located⟩
  obtain ⟨ps,order,list,done⟩ := built valid (i := alloc.vec.Vec.len s.plans) rfl rfl run clean
  exact ⟨valid,⟨ps,order,list⟩,done⟩

end RustM4.Configured.SourceFinalPlans
