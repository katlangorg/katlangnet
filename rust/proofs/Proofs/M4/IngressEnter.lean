import Proofs.M4.IngressEnlist
import Proofs.M4.IngressTasks

namespace RustM4.Ownership.Enrollment

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {root : graph.Instance} {x y : scope.Builder}

theorem entered {e : scope.Entry} (prior : Entering x.scopes root e)
    (run : scope.Builder.enter x g e = .ok y) : RootIndex y.scopes root := by
  unfold scope.Builder.enter at run
  obtain ⟨l,atId,run⟩ := returned run
  have read : x.scopes.levels.val[e.body.val]? = some l := by
    cases eq : x.scopes.levels.val[e.body.val]? with
    | none => simp [scope.Scopes.level,fetch,eq] at atId
    | some b =>
      have get : scope.Scopes.level x.scopes e.body = .ok b := by simp [scope.Scopes.level,fetch,eq]
      rw [Result.ok_injective (get.symm.trans atId)]
  by_cases free : l.ingress = none
  case neg =>
    have yes : core.option.Option.is_some l.ingress = true := by
      cases eq : l.ingress
      · exact False.elim (free eq)
      · rfl
    simp only [yes,↓reduceIte] at run
    cases Result.ok_injective run
    exact occupied prior read free
  have no : core.option.Option.is_some l.ingress = false := by simp [free]
  simp only [no,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨p,outer⟩,_,run⟩ := returned run
  obtain ⟨s,register,run⟩ := returned run
  obtain ⟨t,put,run⟩ := returned run
  obtain ⟨container,_,run⟩ := returned run
  obtain ⟨u,seen,run⟩ := returned run
  obtain ⟨⟨level,back⟩,editAt,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨z,b⟩,changed,run⟩ := returned run
  have head := region (enlisted prior read free register put) seen
  have stored : z = back {level with children := v} := by
    split at changed <;> exact (Prod.mk.inj (Result.ok_injective changed)).1.symm
  have starts : RootIndex z root := stored.symm ▸ head.edit editAt _ rfl
  let next := {x with scopes := z,prelude := p}
  have eq : y.scopes = z := by
    cases b with
    | true => exact family next g e.body e.parent y run
    | false => exact ordinary next g e.body a.opens y run
  rwa [eq]

end RustM4.Ownership.Enrollment
