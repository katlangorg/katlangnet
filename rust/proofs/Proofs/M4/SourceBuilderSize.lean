import Proofs.M4.IngressRegister
import Proofs.M4.IngressTasks
import Proofs.M4.Origins

/-! A returned scope table has one level for every body of its graph.
The empty table is padded to the body count before the first
registration. Every later write replaces one level in place, so no
traversal bound is needed. A revisited body, a family, a pending
region and a build without a source root are all included. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Access.Root Ownership

namespace SourceBuilderSize

variable {g : graph.Graph} {s t : scope.Scopes} {x y : scope.Builder}
  {i : graph.Instance}

private theorem edited {l : scope.Level} {back : scope.Level → scope.Scopes}
    (call : scope.Scopes.edit s i = .ok (l,back)) (v : scope.Level) :
    (back v).levels.val.length = s.levels.val.length := by
  cases atId : s.levels.val[i.val]? with
  | none =>
    have get : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice i =
        .ok (s.levels.val[i.val]?,s.levels.slice.set_opt i) := RustM3.update _ _
    simp [scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,get,atId] at call
  | some a =>
    cases Result.ok_injective (call.symm.trans (Ownership.edit atId))
    simp [locate,RustM3.write_val]

private theorem registered {parent how id}
    (call : scope.Scopes.register s g i parent how id = .ok t) :
    t.levels.val.length = s.levels.val.length := by
  obtain ⟨_,_,_,_,_,_,eq⟩ := Enrollment.registration call
  simp [eq,locate,RustM3.write_val]

private theorem enlisted (call : scope.Scopes.enlist s i = .ok t) :
    t.levels.val.length = s.levels.val.length := by
  rw [scope.Scopes.enlist] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  exact edited write _

private theorem placed {j}
    (call : scope.deferred.Scopes.enter_region s g i j = .ok t) :
    t.levels.val.length = s.levels.val.length := by
  rw [scope.deferred.Scopes.enter_region] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨u,_⟩,make,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  refine (edited write _).trans ?_
  split at make
  · obtain ⟨_,_,make⟩ := returned make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    rfl
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  rfl

private theorem enter {e : scope.Entry} (run : scope.Builder.enter x g e = .ok y) :
    y.scopes.levels.val.length = x.scopes.levels.val.length := by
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
  obtain ⟨_,enlist,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,region,run⟩ := returned run
  obtain ⟨⟨level,back⟩,write,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨z,b⟩,changed,run⟩ := returned run
  have stored : z = back {level with children := v} := by
    split at changed <;> exact (Prod.mk.inj (Result.ok_injective changed)).1.symm
  let next := {x with scopes := z,prelude := p}
  have eq : y.scopes = z := by
    cases b with
    | true => exact Enrollment.family next g e.body e.parent y run
    | false => exact Enrollment.ordinary next g e.body a.opens y run
  rw [eq,stored,edited write,placed region,enlisted enlist,registered register]

private theorem visit {n r} (run : scope.Builder.visit x g n r = .ok y) :
    y.scopes.levels.val.length = x.scopes.levels.val.length := by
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
    have same := edited write {l with occurrences := v}
    generalize a.term = term at run
    cases term
    case Block =>
      cases op : r.in_open <;> rw [op] at run <;> rw [Enrollment.begins run] <;> exact same
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact same

private theorem step {item} (run : scope.Builder.step x g item = .ok y) :
    y.scopes.levels.val.length = x.scopes.levels.val.length := by
  unfold scope.Builder.step at run
  cases item with
  | Enter => exact enter run
  | Visit => exact visit run
  | Children =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    rcases o with _|⟨_,_⟩
    · cases Result.ok_injective run; rfl
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    rfl

private theorem loop (g : graph.Graph) :
    ∀ x : scope.Builder, Returns
      (fun p : scope.Scopes × prelude.Prelude =>
        p.1.levels.val.length = x.scopes.levels.val.length)
      (scope.Builder.run_loop x g) := by
  apply scope.Builder.run_loop.fixpoint_induct g
    (motive := fun loop => ∀ x : scope.Builder, Returns
      (fun p : scope.Scopes × prelude.Prelude =>
        p.1.levels.val.length = x.scopes.levels.val.length) (loop x))
  · frame_admissible
  · intro loop ih x p run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some item =>
      obtain ⟨y,action,run⟩ := returned run
      have kept := step action
      exact (ih y p run).trans kept

private theorem fresh (make : scope.Scopes.new = .ok s)
    (expand : scope.Scopes.extend s g = .ok t) :
    t.levels.val.length = g.bodies.val.length := by
  obtain ⟨v,build,filled⟩ := new_levels g s rfl
  simp only [scope.Scopes.extend,build,padded,bind_ok,uncurry_apply_pair] at expand
  obtain ⟨_,_,expand⟩ := returned expand
  obtain ⟨_,_,expand⟩ := returned expand
  cases Result.ok_injective expand
  rw [scope.Scopes.new] at make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  simp [filled]

end SourceBuilderSize

open SourceBuilderSize in
/-- The exact number of levels after any returned build. The graph is
arbitrary and the source root may be absent. -/
theorem source_builder_size {g : graph.Graph} {p : prelude.Prelude}
    {entry : Option graph.Instance} {s : scope.Scopes} (call : scope.build g p entry = .ok s) :
    s.levels.val.length = g.bodies.val.length := by
  rw [scope.build] at call
  obtain ⟨_,init,call⟩ := returned call
  obtain ⟨_,expand,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,top,call⟩ := returned call
  obtain ⟨m,math,call⟩ := returned call
  obtain ⟨x,beginAt,call⟩ := returned call
  have start : x.scopes = m := by
    cases entry with
    | none => cases Result.ok_injective beginAt; rfl
    | some i => exact Enrollment.begins beginAt
  rw [scope.Builder.run] at call
  obtain ⟨⟨q,r⟩,run,call⟩ := returned call
  change inspected q g r = Result.ok s at call
  have last := congrArg List.length (inspection_keeps_sites call).levels
  simp only [List.length_map] at last
  rw [last,loop g x (q,r) run,start,registered math,registered top,fresh init expand]

end RustM4.Clauses
