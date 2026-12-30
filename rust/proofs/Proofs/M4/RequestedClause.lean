import Proofs.M4.PermissionStage
import Proofs.M4.PendingSource

/-! A selected clause is an entered arm of an admitted root.
The source of the request is the first matching pending record
in its module table, including the original blame site. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM3.Projection

variable {t : RustM3.Units} {cap : Usize} {profile : reader.Profile}
  {ops : Slice prelude.Operation} {policy : budget.Policy} {inputs : Option modules.source.Inputs}
  {a : Analysis} {body : graph.Instance} {r : materialization.Request}

def EnteredArm (a : Analysis) (body : graph.Instance) (r : materialization.Request) : Prop :=
  ∃ l family index item, a.scopes.levels.val[body.val]? = some l ∧
    l.serial ≠ 0#usize ∧ l.ingress = some (.Arm family index) ∧
    (a.modules.deferred.val.find? fun x => x.body == body) = some item ∧
    r = ⟨item,⟨family,index⟩,site a.modules item.owner⟩

theorem entered_arm :
    request a body = some r ↔ a.deferred.admitted = true ∧ EnteredArm a body r := by
  constructor
  · intro found
    unfold request at found
    split at found
    case isFalse => contradiction
    rename_i active
    refine ⟨active,?_⟩
    cases level : a.scopes.levels.val[body.val]? with
    | none => simp [level] at found
    | some l =>
      simp only [level] at found
      split at found
      · contradiction
      rename_i entered
      cases atSite : l.ingress with
      | none => simp [atSite] at found
      | some k =>
        cases k <;> simp only [atSite] at found <;> try contradiction
        obtain ⟨item,hit,rfl⟩ := Option.map_eq_some_iff.mp found
        exact ⟨l,_,_,item,level,entered,atSite,hit,rfl⟩
  rintro ⟨active,l,family,index,item,level,entered,arm,hit,rfl⟩
  simp [request,active,level,entered,arm,find,hit]

theorem requested_iff (run : with_modules t cap profile ops policy inputs = .ok a) :
    materialization.requested a body = .ok (some r) ↔
      a.admission = some .Admitted ∧ EnteredArm a body r := by
  rw [requests,show (Result.ok (request a body) = Result.ok (some r)) ↔ request a body = some r from
    ⟨fun h => Result.ok_injective h,congrArg Result.ok⟩,entered_arm]
  by_cases over : Loading.Over t inputs
  · have skipped := Route.refused_root run over
    have absent : ¬EnteredArm a body r := by
      rintro ⟨_,_,_,_,_,_,_,first,_⟩
      simp [skipped.pending] at first
    simp [absent]
  rw [Permission.permission run over]

theorem request_ready (run : with_modules t cap profile ops policy inputs = .ok a)
    (requesting : request a body = some r) :
    ¬Loading.Over t inputs ∧ a.admission = some .Admitted ∧ a.modules.published = true ∧
      Admissible a ∧ EnteredArm a body r := by
  have within : ¬Loading.Over t inputs := by
    intro over
    have inside := (pending requesting).1
    simp [(Route.refused_root run over).pending] at inside
  obtain ⟨allowed,arm⟩ := entered_arm.mp requesting
  have yes := (Permission.permission run within).mp allowed
  obtain ⟨_,_,published,checked⟩ := Route.entry run within
  have ready := checked.mp (by simp [yes])
  exact ⟨within,yes,published.mpr ready.1,ready,arm⟩

theorem denied (run : with_modules t cap profile ops policy inputs = .ok a)
    (no : a.admission ≠ some .Admitted) (body : graph.Instance) (table : modules.source.Inputs) :
    materialization.requested a body = .ok none ∧ Completion.SelectedBody a body table := by
  have absent : request a body = none := by
    cases found : request a body with
    | none => rfl
    | some => exact (no (request_ready run found).2.1).elim
  exact ⟨by rw [requests,absent],unrequested a body table absent⟩

end RustM4.Clauses
