import Proofs.M4.IngressRows
import Proofs.M4.RootComplete

namespace RustM4.Ownership.Enrollment

open Aeneas.Std katlang_kernel Access.Root

variable {g : graph.Graph} {s t : scope.Scopes} {owner root : graph.Instance}
  {parent : Option graph.Instance} {how : scope.Ingress} {id : graph.Patterns}

private theorem properties (g : graph.Graph) (owner : graph.Instance) :
    ∀ it (s : scope.Scopes), Returns (fun t => SameLevels s t ∧ t.excluded = s.excluded)
      (scope.Scopes.register_loop it s g owner) := by
  apply scope.Scopes.register_loop.fixpoint_induct g owner
    (motive := fun loop => ∀ it (s : scope.Scopes), Returns (fun t => SameLevels s t ∧ t.excluded = s.excluded)
      (loop it s))
  · frame_admissible
  · intro loop ih it s t run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨⟨rfl,rfl,fun h => h⟩,rfl⟩
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,index⟩,_,run⟩ := returned run
      exact ih j {s with properties := index} t run

theorem registration_fields (call : scope.Scopes.register s g owner parent how id = .ok t) :
    t.excluded = s.excluded ∧ (Aligned s.captures → Aligned t.captures) ∧
    t.order = s.order ∧ ∃ x, ∃ l : scope.Level, s.levels.val[owner.val]? = some x ∧ l.ingress = some how ∧
      t.levels = (locate s owner l).levels := by
  cases atId : s.levels.val[owner.val]? with
  | none =>
    have get : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice owner =
        .ok (s.levels.val[owner.val]?,s.levels.slice.set_opt owner) := RustM3.update _ _
    simp [scope.Scopes.register,scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,get,atId] at call
  | some x =>
    rw [scope.Scopes.register,edit atId,bind_ok] at call
    obtain ⟨l,written,call⟩ := returned call
    have entry : l.ingress = some how := rows_kept g owner _ l written
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨it,_,call⟩ := returned call
    obtain ⟨u,put,call⟩ := returned call
    obtain ⟨keep,no⟩ := properties g owner it _ u put
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    have rest : SameLevels u t ∧ t.excluded = u.excluded := by
      rcases o with _|(_|_)
      · cases Result.ok_injective call; exact ⟨⟨rfl,rfl,fun h => h⟩,rfl⟩
      · unfold scope.Scopes.register_signature at call
        obtain ⟨w,_,call⟩ := returned call
        have h := signature_kept g _ _ w t call
        have same := signature_excluded g _ _ w t call
        exact ⟨h,same⟩
      · cases Result.ok_injective call; exact ⟨⟨rfl,rfl,fun h => h⟩,rfl⟩
    obtain ⟨rest,untouched⟩ := rest
    exact ⟨untouched.trans no,fun h => rest.2.2 (keep.2.2 h),rest.1.trans keep.1,x,l,rfl,entry,
      rest.2.1.trans keep.2.1⟩

theorem registration (call : scope.Scopes.register s g owner parent how id = .ok t) :
    (Aligned s.captures → Aligned t.captures) ∧
    t.order = s.order ∧ ∃ x, ∃ l : scope.Level, s.levels.val[owner.val]? = some x ∧ l.ingress = some how ∧
      t.levels = (locate s owner l).levels :=
  (registration_fields call).2

theorem other_level (call : scope.Scopes.register s g owner parent how id = .ok t)
    (other : owner ≠ root) :
    t.order = s.order ∧ t.levels.val[root.val]? = s.levels.val[root.val]? := by
  obtain ⟨_,kept,_,_,_,_,eq⟩ := registration call
  have ne : owner.val ≠ root.val := fun h => other (UScalar.eq_of_val_eq h)
  exact ⟨kept,by simp [eq,locate,RustM3.write_val,ne]⟩

theorem at_owner (call : scope.Scopes.register s g owner parent how id = .ok t) :
    t.order = s.order ∧ ∃ l, t.levels.val[owner.val]? = some l ∧ l.ingress = some how := by
  obtain ⟨_,kept,_,l,prior,entry,eq⟩ := registration call
  have lt := (List.getElem?_eq_some_iff.mp prior).choose
  exact ⟨kept,l,by simp [eq,locate,RustM3.write_val,lt],entry⟩

end RustM4.Ownership.Enrollment
