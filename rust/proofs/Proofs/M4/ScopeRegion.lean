import Relations.M4.Enrollment
import Proofs.M4.Schedule

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {a : graph.Algorithm}
variable {i j : graph.Instance} {l outer : scope.Level}

theorem before_level (home : s.levels.val[j.val]? = some outer) :
    scope.Scopes.before s j =
      .ok (decide (outer.serial ≠ 0#usize ∧ outer.serial ≤ s.earlier)) := by
  simp [scope.Scopes.before,scope.Scopes.entered,scope.Scopes.current,fetch,home]
  split_ifs <;> simp_all

theorem seen_level (read : g.bodies.val[i.val]? = some a)
    (home : s.levels.val[j.val]? = some outer) :
    scope.deferred.Scopes.seen s g i j = .ok (inherited s.earlier a outer) := by
  have found := (Admit.body_iff g _ _).mpr read
  have atHome : scope.Scopes.level s j = .ok outer := by simp [scope.Scopes.level,fetch,home]
  simp [scope.deferred.Scopes.seen,found,core.option.Option.is_some,before_level home,
    atHome,inherited,Option.isSome_iff_ne_none]
  split_ifs <;> simp_all

def regionAt (s : scope.Scopes) (i : graph.Instance) (l : scope.Level)
    (v : Vec graph.Instance) (u : Vec Bool) (k : Usize) (seen : Bool) :=
  locate {s with regions := v, unused := u} i {l with region := k, judged := seen}

theorem set_region (read : g.bodies.val[i.val]? = some a)
    (level : s.levels.val[i.val]? = some l) (home : s.levels.val[j.val]? = some outer)
    (space : s.regions.val.length < Usize.max) (room : s.unused.val.length < Usize.max) :
    ∃ v u k, scope.deferred.Scopes.enter_region s g i j = .ok (regionAt s i l v u k (inherited s.earlier a outer)) ∧
      k.val = ordinal s a outer ∧
      v.val = (if a.pending then s.regions.val ++ [i] else s.regions.val) ∧
      u.val = (if a.pending then s.unused.val ++ [true] else s.unused.val) := by
  have found := (Admit.body_iff g _ _).mpr read
  have atHome : scope.Scopes.level s j = .ok outer := by simp [scope.Scopes.level,fetch,home]
  cases pending : a.pending with
  | true =>
    obtain ⟨v,push,eq⟩ := RustM2.push s.regions i space
    obtain ⟨u,put,size⟩ := RustM2.push s.unused true room
    have write := edit (s := {s with regions := v,unused := u}) level
    have seen := seen_level (s := {s with regions := v,unused := u}) read home
    exact ⟨v,u,alloc.vec.Vec.len v,
      by simp [scope.deferred.Scopes.enter_region,found,pending,push,put,seen,write,regionAt],
      by simp [ordinal,pending,eq],by simpa using eq,by simpa using size⟩
  | false =>
    cases m : a.module with
    | none =>
      exact ⟨s.regions,s.unused,outer.region,
        by simp [scope.deferred.Scopes.enter_region,found,pending,m,core.option.Option.is_some,
          atHome,seen_level read home,edit level,regionAt],
        by simp [ordinal,pending,m],by simp,by simp⟩
    | some _ =>
      exact ⟨s.regions,s.unused,0#usize,
        by simp [scope.deferred.Scopes.enter_region,found,pending,m,core.option.Option.is_some,
          seen_level read home,edit level,regionAt],
        by simp [ordinal,pending,m],by simp,by simp⟩

theorem elsewhere (s : scope.Scopes) (l : scope.Level) (ne : i ≠ j) :
    (locate s i l).levels.val[j.val]? = s.levels.val[j.val]? := by
  have distinct : i.val ≠ j.val := fun h => ne (UScalar.eq_of_val_eq h)
  simp [locate,RustM3.write_val,distinct]

theorem entered (s : scope.Scopes) (l : scope.Level) (inRange : i.val < s.levels.val.length) :
    (locate s i l).levels.val[i.val]? = some l := by
  simp [locate,RustM3.write_val,inRange]

end RustM4.Ownership
