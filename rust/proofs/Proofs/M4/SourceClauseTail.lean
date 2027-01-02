import Proofs.M4.SourceSelectionGuard
import Proofs.M4.SourceClauseExit
import Proofs.M4.ClauseFrame

/-! Selection on a fresh request. The compiler runs only on a clean,
settled load. On failure it is the copied handle that may need renewal,
whereas the saved import count belongs to the original owner. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source RustM3.Projection

/-- Only admission exposes the accepted view to the host comparison. -/
def Disposition (P : Analysis → Prop) (mark : Attempt) (spreads : Bool)
    (i : graph.Instance) (a : Analysis) : Prop :=
  (a.admission = some .Admitted → P a) ∧ (a.admission ≠ some .Admitted → Renewal a mark spreads i)

/-- The two sites that can require renewal, with the respective module tables. -/
def Hearing (P : Analysis → Prop) (mark : Attempt) (spreads : Bool)
    (r : materialization.Request) (i : graph.Instance) (a : Analysis) : Prop :=
  (Eligible a →
    ∃ b, materialization.judge {a with modules := {a.modules with published := true}} r i = .ok b ∧
      Disposition P mark spreads i b) ∧
  (¬Eligible a → ∀ m, Modules.refund {a.modules with published := false} mark = .ok m →
    Renewal {a with modules := m} mark spreads i)

/-- The outstanding production passes starting from the fresh sink. -/
def Resume (P : Analysis → Prop) (r : materialization.Request) (table : Inputs)
    (first : Analysis) : Prop :=
  ∃ item second third,
    materialization.copied first r.item = .ok (item,second) ∧
    materialization.load second r item table = .ok third ∧
    let clear := third.reports.errors = 0#usize ∧ third.provisional = false ∧ third.meter.failure = none
    let ready := Hearing P (checkpoint first.modules r.item.owner) first.facts.spreads r item.body
    (clear → ∃ stage, materialization.compile third item r.place = .ok stage ∧ ready stage) ∧
    (¬clear → ready third)

private theorem close_selection {P : Analysis → Prop} {mark : Attempt} {spreads : Bool}
    {i : graph.Instance} {a : Analysis} (done : Disposition P mark spreads i a) :
    ∃ z, (do
      let (o,b) ← (match a.admission with
        | none => Result.ok (none,false)
        | some v => do
          let yes ← (match v with
            | admission.Verdict.Malformed => Result.ok false
            | admission.Verdict.Structure _ => Result.ok false
            | admission.Verdict.Incoming _ => Result.ok false
            | admission.Verdict.Refused _ => Result.ok false
            | admission.Verdict.Limit _ => Result.ok false
            | admission.Verdict.Admitted => Result.ok true)
          Result.ok (a.admission,yes))
      if b then Result.ok {a with admission := o}
      else materialization.withdraw {a with admission := o} mark spreads i) = .ok z ∧
        (z.admission = some .Admitted → P z) := by
  by_cases yes : a.admission = some .Admitted
  · have eq : {a with admission := some .Admitted} = a := by rw [←yes]
    exact ⟨a,by simp [yes,eq],done.1⟩
  obtain ⟨z,run,same⟩ := withdraw (done.2 yes)
  refine ⟨z,?_,fun h => (yes (same.symm.trans h)).elim⟩
  cases v : a.admission with
  | none =>
    have eq : {a with admission := none} = a := by rw [←v]
    simp [eq,run]
  | some code =>
    have eq : {a with admission := some code} = a := by rw [←v]
    cases code <;> first | exact (yes v).elim | simp [eq,run]

theorem resume_when_small {a first : Analysis} {r : materialization.Request}
    {table : Inputs} {P : Analysis → Prop} (start : materialization.begin a r = .ok first)
    (fresh : r.item.refused = none)
    (rest : Configured.SourceGraphRoom.Fits first.program first.deferred.policy →
      Resume P r table first) :
    ∃ b, materialization.select a r table = .ok b ∧ (b.admission = some .Admitted → P b) := by
  obtain ⟨over,checked,eq⟩ := Configured.SourceGraphRoom.source_guard first.program first.deferred.policy
  by_cases big : over = true
  · have size : ¬Configured.SourceGraphRoom.Fits first.program first.deferred.policy :=
      fun h => Bool.false_ne_true ((eq.mpr h).symm.trans big)
    obtain ⟨z,began,_,program,_,deferred,_⟩ := source_clause_begin a r
    cases Result.ok_injective (began.symm.trans start)
    rw [program,deferred] at size
    obtain ⟨b,run,_,_,_,_,_,no,_⟩ :=
      Configured.SourceGraphRoom.source_selection_excess a r table fresh size
    exact ⟨b,run,by simp [no]⟩
  have small := Bool.eq_false_iff.mpr big
  specialize rest (eq.mp small)
  rw [small] at checked
  obtain ⟨item,second,third,copy,load,yes,no⟩ := rest
  have orig := loaded (copied (started start) copy) load
  let mark := checkpoint first.modules r.item.owner
  let ready := Hearing P mark first.facts.spreads r item.body
  have advance : ∃ stage,
      (if third.reports.errors = 0#usize then
        if third.provisional then Result.ok third else
        if core.option.Option.is_none third.meter.failure then
          materialization.compile third item r.place else Result.ok third
      else Result.ok third) = .ok stage ∧ ready stage ∧ Origin a.document r.item.body stage := by
    by_cases clear : third.reports.errors = 0#usize ∧ third.provisional = false ∧
        third.meter.failure = none
    · obtain ⟨stage,run,use⟩ := yes clear
      refine ⟨stage,?_,use,compiled orig run⟩
      simp [clear.1,clear.2.1,clear.2.2,core.option.Option.is_none,run]
    refine ⟨third,?_,no clear,orig⟩
    by_cases ok : third.reports.errors = 0#usize
    · cases h : third.provisional <;> cases f : third.meter.failure <;>
        first | exact (clear ⟨ok,h,f⟩).elim | simp [ok,core.option.Option.is_none]
    simp [ok]
  obtain ⟨stage,prepare,gate,stable⟩ := advance
  obtain ⟨b,decide,test⟩ := Route.decision stage
  rw [materialization.select,start,bind_ok,fresh,checked,bind_ok,ite_eq_right Bool.false_ne_true,
    attempt,bind_ok,copy,bind_ok,
    uncurry_apply_pair,load,bind_ok,prepare,bind_ok,decide,bind_ok]
  cases b with
  | false =>
    obtain ⟨m,run,_⟩ := refund {stage.modules with published := false} mark
    have failed : Disposition P mark first.facts.spreads item.body {stage with modules := m} :=
      ⟨fun h => by simp [stable.2.2] at h,fun _ => gate.2 (fun h => Bool.false_ne_true (test.mpr h)) m run⟩
    dsimp only [mark] at run
    simp only [Bool.false_eq_true,↓reduceIte,run,bind_ok,uncurry_apply_pair]
    exact close_selection failed
  | true =>
    obtain ⟨checked,run,done⟩ := gate.1 (test.mp rfl)
    simp only [↓reduceIte,run,bind_ok,uncurry_apply_pair]
    exact close_selection done

theorem resume_selection {a first : Analysis} {r : materialization.Request}
    {table : Inputs} {P : Analysis → Prop} (start : materialization.begin a r = .ok first)
    (fresh : r.item.refused = none) (rest : Resume P r table first) :
    ∃ b, materialization.select a r table = .ok b ∧ (b.admission = some .Admitted → P b) :=
  resume_when_small start fresh (fun _ => rest)

end RustM4.Clauses
