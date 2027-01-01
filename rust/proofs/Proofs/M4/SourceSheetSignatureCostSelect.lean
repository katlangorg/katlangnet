import Proofs.M4.SourceSheetSignatureCostUnit

/-! One turn, with both outcomes of the region lookup. The first
unit and the first equation are both current, so boundary import is skipped. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open signature.rounds signature.select
open SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (into_iter)

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {p : overlay.Map}
  {m t : budget.Meter} {b : Bool} {own : graph.Patterns} {n : Nat}
  {r r' : Reading} {c d : signature.Selection}

structure Ready (g : graph.Graph) (s : scope.Scopes) (own : graph.Patterns)
    (c : signature.Selection) : Prop where
  equations : ∃ b, c.system.equations = single (nominal own b)
  earlier : c.system.earlier = 0#usize
  order : c.system.order.val = s.order.val
  plans : c.plans = alloc.vec.Vec.new _
  answers : Flat c.answers
  uses : Safe g c

private theorem surveyed (eq : c.system.equations = single (nominal own b))
    (prior : Safe g c) (rows : Rows g s p) (root : 0#usize ∈ s.order.val)
    (run : signature.equations.Selection.survey c g s f p keys m = .ok (d,t)) :
    Safe g d ∧ Same c d ∧ t = m := by
  obtain ⟨_,go,stop⟩ := singleIter 0#usize
  rw [signature.equations.Selection.survey,into_iter,bind_ok,
    signature.equations.Selection.survey_loop,go] at run
  simp only [bind_ok,uncurry_apply_pair,equation eq] at run
  obtain ⟨⟨_,_⟩,call,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  rw [signature.equations.Selection.survey_loop,stop,bind_ok] at run
  cases Result.ok_injective run
  exact references rows root prior call

private theorem copy : signature.select.copy keys = .ok (single 0#usize) := by
  obtain ⟨_,go,stop⟩ := singleIter 0#usize
  rw [signature.select.copy,signature.select.append,into_iter,bind_ok,
    signature.select.append_loop,go]
  simp only [bind_ok,uncurry_apply_pair,Configured.Idle.one]
  rw [signature.select.append_loop,stop,bind_ok]
  simp [single]

private theorem issued {k} :
    Selection.select_loop1 c g s f p m k r (single 0#usize) 1#usize = .ok (c,g,m,r) := by
  rw [Selection.select_loop1]
  simp [fetch,single,Configured.Idle.singleton]

private theorem recorded {a i ok} (run : Selection.record_turn c 0#usize i a none = .ok (ok,d)) :
    d.system = c.system ∧ d.plans = c.plans ∧ d.answers = c.answers := by
  rw [Selection.record_turn] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl,rfl⟩

private theorem turn (prior : Ready g s own c) (sets : Keys c.system.units)
    (blank : c.answers = single none) (cells : r.cells = single none)
    (rows : Rows g s p) (root : 0#usize ∈ s.order.val) (bound : Width g own n)
    (run : Selection.select_loop1 c g s f p m 0#usize r (single 0#usize) 0#usize =
      .ok (d,h,t,r')) : Bill m t 2 n ∧ h = g ∧ (t.failure = none → Ready g s own d) := by
  obtain ⟨b,eq⟩ := prior.equations
  rw [Selection.select_loop1] at run
  simp only [fetch,singleGet,bind_ok] at run
  generalize read : (alloc.vec.Vec.deref c.system.units).val[(0#usize : Usize).val]? = set at run
  have allowed : set = some (alloc.vec.Vec.new _) ∨ set = some (single 0#usize) := by
    rcases sets with nil|one
    · rw [nil,singleGet] at read; exact .inl read.symm
    rw [one,singleGet] at read; exact .inr read.symm
  obtain ⟨v,rfl⟩ : ∃ v, set = some v := by
    rcases allowed with h|h <;> exact ⟨_,h⟩
  obtain ⟨w,cloned,run⟩ := returned run
  obtain ⟨⟨a,u⟩,survey,run⟩ := returned run
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,bind_ok,uncurry_apply_pair] at run
  obtain ⟨⟨j,k,q,l⟩,decideAt,run⟩ := returned run
  have cost : Bill m l 2 n ∧ k = g ∧ (l.failure = none → Ready g s own j) := by
    rcases allowed with nil|one
    · cases Option.some.inj nil
      cases Result.ok_injective (cloned.symm.trans Configured.Idle.copy)
      rw [Configured.Idle.survey] at survey
      cases Result.ok_injective survey
      rw [Configured.Idle.empty_unit] at decideAt
      cases Result.ok_injective decideAt
      exact ⟨(Bill.zero _).more (Nat.zero_le _) (Nat.zero_le _),rfl,fun _ => prior⟩
    cases Option.some.inj one
    cases Result.ok_injective (cloned.symm.trans copy)
    obtain ⟨safe,same,time⟩ := surveyed eq prior.uses rows root survey
    obtain ⟨bill,graph,full⟩ := unit (same.equations.trans eq) bound cells
      (same.answers.trans blank) decideAt
    refine ⟨time ▸ bill,graph,fun clear => ?_⟩
    have result := full clear
    refine ⟨⟨b,by rw [result.system,same.equations,eq]⟩,by
      rw [result.system,same.earlier,prior.earlier],by rw [result.system,same.order,prior.order],
      result.plans.trans (same.plans.trans prior.plans),result.answers,?_⟩
    unfold Safe
    rw [result.system]
    exact safe
  obtain ⟨⟨go,z⟩,save,run⟩ := returned run
  have endAt : k = h ∧ l = t ∧ (l.failure = none → z = d) := by
    cases go
    · simp only [Bool.false_eq_true,↓reduceIte,uncurry_apply_pair] at run
      split at run
      · next failed =>
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact ⟨rfl,rfl,fun clear => by simp [clear] at failed⟩
      cases Result.ok_injective run
      exact ⟨rfl,rfl,fun _ => rfl⟩
    simp only [uncurry_apply_pair,↓reduceIte,lift,bind_ok,increment,issued] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl,fun _ => rfl⟩
  rw [←endAt.1,←endAt.2.1]
  refine ⟨cost.1,cost.2.1,fun clear => ?_⟩
  rw [clear] at save
  obtain ⟨system,plans,answers⟩ := recorded save
  rw [←endAt.2.2 clear]
  have ok := cost.2.2 clear
  exact ⟨by rw [system]; exact ok.equations,by rw [system]; exact ok.earlier,
    by rw [system]; exact ok.order,plans.trans ok.plans,by rw [answers]; exact ok.answers,
    by unfold Safe; rw [system]; exact ok.uses⟩

theorem select (start : Prepared own s c) (rows : Rows g s p)
    (root : 0#usize ∈ s.order.val) (regions : s.regions.val = []) (bound : Width g own n)
    (run : Selection.select c g s f p m = .ok (d,h,t)) :
    Bill m t 2 (8 + n) ∧ h = g ∧ (t.failure = none → Ready g s own d) := by
  obtain ⟨b,eq⟩ := start.system.equations
  simp only [Selection.select,lift,bind_ok] at run
  obtain ⟨amount,scale,run⟩ := returned run
  obtain ⟨⟨ok,u⟩,pay,run⟩ := returned run
  have cost : Bill m u 0 8 := by
    obtain ⟨_,read,val⟩ := HostRules.Cost.scaled
      (x := core.num.Usize.saturating_sub (alloc.vec.Vec.len c.system.equations) c.system.earlier)
      (y := 8#usize)
    cases Result.ok_injective (read.symm.trans scale)
    apply (store pay).more le_rfl
    rw [val,eq,singleLen,RustM3.sub_val,start.system.earlier]
    exact Nat.min_le_right _ _
  cases ok
  · cases Result.ok_injective run
    exact ⟨cost.more (by decide) (Nat.le_add_right _ _),rfl,fun clear => (allocated pay clear).elim⟩
  simp only [core.slice.Slice.iter,bind_ok,Configured.Idle.order regions] at run
  obtain ⟨r,new,run⟩ := returned run
  obtain ⟨ranges,_,run⟩ := returned run
  obtain ⟨⟨a,j,k,w⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  rw [start.system.earlier] at loop
  have ready : Ready g s own {c with ranges} :=
    ⟨start.system.equations,start.system.earlier,start.order,start.plans,
     by rw [show ({c with ranges} : signature.Selection).answers = single none from start.answers]
        exact flatNone,unused start.system.uses⟩
  obtain ⟨bill,same,full⟩ := turn ready start.system.units start.answers (freshReading eq new)
    rows root bound loop
  refine ⟨cost.trans bill,same,fun clear => ?_⟩
  have last := full clear
  exact ⟨last.equations,last.earlier,last.order,last.plans,last.answers,last.uses⟩

end RustM4.Sheet.SourceSheetSignatureCost
