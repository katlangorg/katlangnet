import Proofs.M4.Applied
import Proofs.M4.Choice

/-! Resolve the production join between structural settlement, detection,
selection and the ordered rewrite. One selection can include refused
regions. Only a refusal in the current region suppresses this rewrite. -/

namespace RustM4.Applied

open Aeneas.Std katlang_kernel

theorem input_clean {g s f l m t u k v}
    (ok : «structure».settle g s f l m = .ok (t,u,k,v))
    (clean : v.failure = none) : m.failure = none := by
  cases h : m.failure with
  | none => rfl
  | some stop =>
    have stopped (amount : Usize) :
        ∃ w, budget.Meter.record m amount = .ok (false,w) ∧ w.failure = some stop := by
      simp only [budget.Meter.record,lift,bind_ok]
      split
      · exact ⟨m,by simp [budget.Meter.stop,core.option.Option.is_none,h],h⟩
      simp [core.option.Option.is_none,h]
    obtain ⟨w,record,e⟩ := stopped (alloc.vec.Vec.len s.order)
    rw [«structure».settle] at ok
    obtain ⟨_,_,ok⟩ := returned ok
    obtain ⟨⟨_,_,_,_⟩,solve,ok⟩ := returned ok
    rw [«structure».solve.run] at solve
    obtain ⟨_,_,solve⟩ := returned solve
    rw [record,bind_ok] at solve
    cases Result.ok_injective solve
    simp only [uncurry_apply_pair,core.option.Option.is_none,e] at ok
    cases Result.ok_injective ok
    cases e.symm.trans clean

private theorem active {g s f u prior m selected a b}
    (call : signature.complete g s f u prior m = .ok (a,selected,b))
    (done : selected.finished = true) :
    f.settled = true ∧ m.failure = none := by
  by_contra bad
  have off : f.settled = false ∨ m.failure ≠ none := by
    cases h : f.settled <;> simp_all
  have beginAt := call
  rw [signature.complete] at beginAt
  obtain ⟨_,reset,_⟩ := returned beginAt
  rw [Lifting.withheld reset off] at call
  cases Result.ok_injective call
  rw [signature.Selection.reopen] at reset
  obtain ⟨_,_,reset⟩ := returned reset
  obtain ⟨_,_,reset⟩ := returned reset
  cases Result.ok_injective reset
  cases done

structure Resolution (a b : Analysis) : Prop where
  clean : a.meter.failure = none
  clear : b.meter.failure = none
  root : b.root = a.root
  structural : b.structural = a.structural
  finished : b.selection.finished = true
  accepted : Lifting.blocked b.selection 0#usize = false
  stages : ∃ layers budget overlay detected picked charged empty r last,
    «structure».settle a.program a.scopes a.facts a.deferred.layers a.meter =
      .ok (b.scopes,b.facts,layers,budget) ∧
    materialization.Deferred.retain {a.deferred with layers := layers}
      a.program b.scopes a.prelude = .ok b.deferred ∧
    katlang_kernel.overlay.Map.extend a.map a.program = .ok empty ∧
    katlang_kernel.overlay.Map.detect empty a.program b.facts b.scopes = .ok (overlay,detected) ∧
    signature.complete detected b.scopes b.facts overlay a.selection budget =
      .ok (picked,b.selection,charged) ∧
    rewrite.Rewrites.empty = .ok r ∧
    Process b.scopes b.facts b.selection ⟨picked,overlay,charged,r⟩ b.selection.system.order.val
      ⟨b.program,b.map,b.meter,last⟩ ∧ b.rewrites = {last with complete := true}

theorem Resolution.settled {a b} (chain : Resolution a b) : b.facts.settled = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,finish,_⟩ := chain.stages
  exact (active finish chain.finished).1

set_option maxHeartbeats 2200000 in
theorem rewrite_route {a root b} (call : resolve a root = .ok b)
    (start : a.selection.finished = false) (complete : b.rewrites.complete = true) :
    (Resolution a b ∧ a.structural = none) ∧
    ∃ layers budget overlay detected picked charged empty,
      «structure».settle a.program a.scopes a.facts a.deferred.layers a.meter =
        .ok (b.scopes,b.facts,layers,budget) ∧
      katlang_kernel.overlay.Map.extend a.map a.program = .ok empty ∧
      katlang_kernel.overlay.Map.detect empty a.program b.facts b.scopes = .ok (overlay,detected) ∧
      signature.complete detected b.scopes b.facts overlay a.selection budget =
        .ok (picked,b.selection,charged) ∧
      rewrite.apply picked overlay b.scopes b.facts b.selection charged =
        .ok (b.rewrites,b.program,b.map,b.meter) := by
  rw [resolve] at call
  obtain ⟨⟨s,f,l,m⟩,settle,call⟩ := returned call
  obtain ⟨d,retain,call⟩ := returned call
  obtain ⟨empty,extend,call⟩ := returned call
  obtain ⟨⟨g,u⟩,det,call⟩ := returned call
  obtain ⟨⟨picked,clock,sel⟩,choice,call⟩ := returned call
  obtain ⟨⟨r,raw,v,exit⟩,applyStep,call⟩ := returned call
  obtain ⟨⟨raw',exit',v',_,saved⟩,detection,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  have actual : raw' = raw ∧ exit' = exit ∧ v' = v ∧ saved = r := by
    split at detection
    · obtain ⟨_,_,detection⟩ := returned detection
      obtain ⟨⟨_,_⟩,reports,detection⟩ := returned detection
      cases Result.ok_injective detection
      split at reports
      · obtain ⟨_,_,reports⟩ := returned reports
        cases Result.ok_injective reports
        exact ⟨rfl,rfl,rfl,rfl⟩
      cases Result.ok_injective reports
      exact ⟨rfl,rfl,rfl,rfl⟩
    cases Result.ok_injective detection
    exact ⟨rfl,rfl,rfl,rfl⟩
  rcases actual with ⟨u1,u2,u3,u4⟩
  subst raw' exit' v' saved
  have ready : r.complete = true := by
    split at call
    · assumption
    dsimp only at call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      split at call
      · obtain ⟨_,_,call⟩ := returned call
        cases Result.ok_injective call
        exact complete
      split at call
      · obtain ⟨_,_,call⟩ := returned call
        cases Result.ok_injective call
        cases complete
      cases Result.ok_injective call
      exact complete
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      cases complete
    cases Result.ok_injective call
    exact complete
  simp only [ready,↓reduceIte] at call
  obtain ⟨_,_,delivered⟩ := returned call
  obtain ⟨clean,_,done,accepted,r₀,last,beginAt,steps,formed⟩ := all applyStep ready
  cases Result.ok_injective delivered
  split at choice
  · rename_i permitted
    have admitted : a.structural = none := by
      cases h : a.structural <;> simp [h,core.option.Option.is_none] at permitted ⊢
    obtain ⟨⟨_,_,_⟩,finish,choice⟩ := returned choice
    cases Result.ok_injective choice
    have clear := (active finish done).2
    simp only [clear,core.option.Option.is_none] at det
    obtain ⟨⟨_,_⟩,detect,det⟩ := returned det
    cases Result.ok_injective det
    refine ⟨⟨?_,admitted⟩,l,m,_,_,_,_,empty,settle,extend,detect,finish,applyStep⟩
    refine ⟨input_clean settle clear,clean,rfl,rfl,done,accepted,
      l,m,_,_,_,_,empty,r₀,last,settle,retain,extend,detect,finish,beginAt,?_,formed⟩
    exact steps
  cases Result.ok_injective choice
  cases start.symm.trans done

theorem starting {a root b} (call : resolve a root = .ok b)
    (start : a.selection.finished = false) (complete : b.rewrites.complete = true) :
    Resolution a b ∧ a.structural = none :=
  (rewrite_route call start complete).1

theorem resolution {a root b} (call : resolve a root = .ok b)
    (start : a.selection.finished = false) (complete : b.rewrites.complete = true) :
    Resolution a b :=
  (starting call start complete).1

end RustM4.Applied
