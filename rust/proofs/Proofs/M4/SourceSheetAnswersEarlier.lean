import Proofs.M4.ExclusionEntry
import Proofs.M4.Origins
import Proofs.M4.RootSettle

/-! As in SourceFinalPlansStart, follow the scalar copied by scope construction.
Here it is the number of bodies preceding the unit, used by Scopes.place. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel Access.Root Ownership Ownership.Enrollment

variable {g : graph.Graph} {s t : scope.Scopes} {x y : scope.Builder}
  {i : graph.Instance}

private theorem stored {l : scope.Level} {back : scope.Level → scope.Scopes}
    (call : scope.Scopes.edit s i = .ok (l,back)) (v : scope.Level) :
    (back v).earlier = s.earlier := by
  cases atId : s.levels.val[i.val]? with
  | none =>
    have get : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice i =
        .ok (s.levels.val[i.val]?,s.levels.slice.set_opt i) := RustM3.update _ _
    simp [scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,get,atId] at call
  | some a =>
    cases Result.ok_injective (call.symm.trans (Ownership.edit atId))
    rfl

private theorem members (g : graph.Graph) (owner : graph.Instance) :
    ∀ it (s : scope.Scopes), Returns (fun t : scope.Scopes => t.earlier = s.earlier)
      (scope.Scopes.register_loop it s g owner) := by
  apply scope.Scopes.register_loop.fixpoint_induct g owner
    (motive := fun loop => ∀ it (s : scope.Scopes),
      Returns (fun t : scope.Scopes => t.earlier = s.earlier) (loop it s))
  · frame_admissible
  · intro loop ih it s t run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,index⟩,_,run⟩ := returned run
      exact ih j {s with properties := index} t run

private theorem binders (g : graph.Graph) (id : graph.Patterns) :
    ∀ (s : scope.Scopes) w, Returns (fun t : scope.Scopes => t.earlier = s.earlier)
      (scope.Scopes.register_signature_loop g s id w) := by
  apply scope.Scopes.register_signature_loop.fixpoint_induct g id
    (motive := fun loop => ∀ (s : scope.Scopes) w,
      Returns (fun t : scope.Scopes => t.earlier = s.earlier) (loop s w))
  · frame_admissible
  · intro loop ih s w t run
    dsimp only at run
    obtain ⟨⟨o,v⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some p =>
      obtain ⟨u,put,run⟩ := returned run
      refine (ih u v t run).trans ?_
      unfold scope.Scopes.register_pattern at put
      split at put
      · obtain ⟨⟨_,_⟩,_,put⟩ := returned put
        cases Result.ok_injective put
        rfl
      all_goals cases Result.ok_injective put; rfl

private theorem registered {owner parent how id}
    (call : scope.Scopes.register s g owner parent how id = .ok t) : t.earlier = s.earlier := by
  rw [scope.Scopes.register] at call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨it,_,call⟩ := returned call
  obtain ⟨u,put,call⟩ := returned call
  have kept := (members g owner it _ u put).trans (stored write _)
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  rcases o with _|(_|_)
  · cases Result.ok_injective call; exact kept
  · unfold scope.Scopes.register_signature at call
    obtain ⟨w,_,call⟩ := returned call
    exact (binders g _ _ w t call).trans kept
  · cases Result.ok_injective call; exact kept

private theorem enlisted (call : scope.Scopes.enlist s i = .ok t) : t.earlier = s.earlier := by
  rw [scope.Scopes.enlist] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  exact stored write _

private theorem enters {j}
    (call : scope.deferred.Scopes.enter_region s g i j = .ok t) : t.earlier = s.earlier := by
  rw [scope.deferred.Scopes.enter_region] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨u,_⟩,make,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  refine (stored write _).trans ?_
  split at make
  · obtain ⟨_,_,make⟩ := returned make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    rfl
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  rfl

private theorem entered {e : scope.Entry} (run : scope.Builder.enter x g e = .ok y) :
    y.scopes.earlier = x.scopes.earlier := by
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
  have from_back : z = back {level with children := v} := by
    split at changed <;> exact (Prod.mk.inj (Result.ok_injective changed)).1.symm
  let next := {x with scopes := z,prelude := p}
  have eq : y.scopes = z := by
    cases b with
    | true => exact family next g e.body e.parent y run
    | false => exact ordinary next g e.body a.opens y run
  rw [eq,from_back,stored editAt,enters seen,enlisted put,registered register]

private theorem visited {n r} (run : scope.Builder.visit x g n r = .ok y) :
    y.scopes.earlier = x.scopes.earlier := by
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
    have same := stored write {l with occurrences := v}
    generalize a.term = term at run
    cases term
    case Block =>
      cases op : r.in_open <;> rw [op] at run <;> rw [begins run] <;> exact same
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact same

private theorem task {item} (run : scope.Builder.step x g item = .ok y) :
    y.scopes.earlier = x.scopes.earlier := by
  unfold scope.Builder.step at run
  cases item with
  | Enter => exact entered run
  | Visit => exact visited run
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

private theorem tasks (g : graph.Graph) :
    ∀ x : scope.Builder, Returns
      (fun p : scope.Scopes × prelude.Prelude => p.1.earlier = x.scopes.earlier)
      (scope.Builder.run_loop x g) := by
  apply scope.Builder.run_loop.fixpoint_induct g
    (motive := fun loop => ∀ x : scope.Builder, Returns
      (fun p : scope.Scopes × prelude.Prelude => p.1.earlier = x.scopes.earlier) (loop x))
  · frame_admissible
  · intro loop ih x p run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some item =>
      obtain ⟨y,action,run⟩ := returned run
      have kept := task action
      exact (ih y p run).trans kept

private theorem fresh {u} (make : scope.Scopes.new = .ok s)
    (expand : scope.Scopes.extend s g = .ok u) : u.earlier = 0#usize := by
  obtain ⟨_,build,_⟩ := new_levels g s rfl
  simp only [scope.Scopes.extend,build,padded,bind_ok,uncurry_apply_pair] at expand
  obtain ⟨_,_,expand⟩ := returned expand
  obtain ⟨_,_,expand⟩ := returned expand
  cases Result.ok_injective expand
  rw [scope.Scopes.new] at make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  rfl

/-- No previously enrolled bodies precede the worksheet. -/
theorem build_earlier {p entry} (built : scope.build g p entry = .ok t) : t.earlier = 0#usize := by
  rw [scope.build] at built
  obtain ⟨_,init,built⟩ := returned built
  obtain ⟨_,expand,built⟩ := returned built
  obtain ⟨_,_,built⟩ := returned built
  obtain ⟨_,top,built⟩ := returned built
  obtain ⟨s,math,built⟩ := returned built
  obtain ⟨x,beginAt,built⟩ := returned built
  have start : x.scopes = s := by
    cases entry with
    | none => cases Result.ok_injective beginAt; rfl
    | some i => exact begins beginAt
  rw [scope.Builder.run] at built
  obtain ⟨⟨q,r⟩,run,built⟩ := returned built
  change inspected q g r = Result.ok t at built
  have first : q.earlier = x.scopes.earlier := tasks g x (q,r) run
  rw [(inspection_keeps_sites built).earlier,first,start,registered math,registered top,
    fresh init expand]

end RustM4.Sheet.SourceSheetAnswers
