import Proofs.M4.IngressRegister
import Proofs.M4.IngressTasks

/-! No lexical registration excludes an inferred name. This is a
frame property of the builder, even for an entry it already saw.
Exclusion starts in the later settlement pass. -/

namespace RustM4.Ownership.Enrollment

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s t : scope.Scopes} {x y : scope.Builder}
  {i : graph.Instance}

private theorem kept {l : scope.Level} {back : scope.Level → scope.Scopes}
    (call : scope.Scopes.edit s i = .ok (l,back)) (v : scope.Level) :
    (back v).excluded = s.excluded := by
  cases atId : s.levels.val[i.val]? with
  | none =>
    have get : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice i =
        .ok (s.levels.val[i.val]?,s.levels.slice.set_opt i) := RustM3.update _ _
    simp [scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,get,atId] at call
  | some a =>
    cases Result.ok_injective (call.symm.trans (Ownership.edit atId))
    rfl

private theorem enlist (call : scope.Scopes.enlist s i = .ok t) :
    t.excluded = s.excluded := by
  rw [scope.Scopes.enlist] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  exact kept write _

private theorem enter_region {j}
    (call : scope.deferred.Scopes.enter_region s g i j = .ok t) :
    t.excluded = s.excluded := by
  rw [scope.deferred.Scopes.enter_region] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨u,_⟩,make,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  refine (kept write _).trans ?_
  split at make
  · obtain ⟨_,_,make⟩ := returned make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    rfl
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  rfl

theorem excluded_enter {e : scope.Entry} (run : scope.Builder.enter x g e = .ok y) :
    y.scopes.excluded = x.scopes.excluded := by
  unfold scope.Builder.enter at run
  obtain ⟨l,_,run⟩ := returned run
  by_cases used : core.option.Option.is_some l.ingress = true
  · simp only [ite_eq_left used] at run
    cases Result.ok_injective run
    rfl
  simp only [ite_eq_right used] at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨p,_⟩,_,run⟩ := returned run
  obtain ⟨_,register,run⟩ := returned run
  obtain ⟨_,put,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,seen,run⟩ := returned run
  obtain ⟨⟨level,back⟩,editAt,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨z,b⟩,changed,run⟩ := returned run
  have stored : z = back {level with children := v} := by
    split at changed <;> exact (Prod.mk.inj (Result.ok_injective changed)).1.symm
  let next := {x with scopes := z,prelude := p}
  have eq : y.scopes = z := by
    cases b with
    | true => exact family next g e.body e.parent y run
    | false => exact ordinary next g e.body a.opens y run
  rw [eq,stored,kept editAt,enter_region seen,enlist put,(registration_fields register).1]

theorem excluded_visit {n r} (run : scope.Builder.visit x g n r = .ok y) :
    y.scopes.excluded = x.scopes.excluded := by
  unfold scope.Builder.visit at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some slot =>
    cases slot
    case some => cases Result.ok_injective run; rfl
    obtain ⟨⟨l,_⟩,write,run⟩ := returned run
    obtain ⟨v,_,run⟩ := returned run
    obtain ⟨a,_,run⟩ := returned run
    have same := kept write {l with occurrences := v}
    generalize a.term = term at run
    cases term
    case Block =>
      cases op : r.in_open <;> rw [op] at run <;> rw [begins run] <;> exact same
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact same

end RustM4.Ownership.Enrollment
