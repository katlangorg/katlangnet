import Proofs.M4.RootOrder
import Proofs.M4.ScopeRegister

/-! Inspecting a load-bearing region can change flags on an existing
level. Such an edit cannot give the level a different ingress. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {s : scope.Scopes} {root id : graph.Instance}

/-- Registry consistency accompanies the unique root, including
through provisional scopes, inspection, and final registration. -/
structure RootIndex (t : scope.Scopes) (id : graph.Instance) : Prop extends Starts t id where
  index : Aligned t.captures

theorem RootIndex.same (h : RootIndex s root) {t : scope.Scopes}
    (order : t.order = s.order) (levels : t.levels = s.levels)
    (captures : t.captures = s.captures) : RootIndex t root :=
  ⟨⟨by rw [order]; exact h.head,by rw [levels]; exact h.level⟩,by rw [captures];exact h.index⟩

theorem RootIndex.edit (h : RootIndex s root) {l : scope.Level} {back : scope.Level → scope.Scopes}
    (run : scope.Scopes.edit s id = .ok (l,back))
    (v : scope.Level) (same : v.ingress = l.ingress) : RootIndex (back v) root := by
  cases atId : s.levels.val[id.val]? with
  | none =>
    have get : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice id =
        .ok (s.levels.val[id.val]?,s.levels.slice.set_opt id) := RustM3.update _ _
    simp [scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,get,atId] at run
  | some a =>
    cases Result.ok_injective (run.symm.trans (Ownership.edit atId))
    obtain ⟨u,read,kind⟩ := h.level
    refine ⟨⟨h.head,?_⟩,h.index⟩
    by_cases eq : id.val = root.val
    · rw [eq] at atId
      cases Option.some.inj (read.symm.trans atId)
      have lt := (List.getElem?_eq_some_iff.mp atId).choose
      exact ⟨v,by simp [locate,RustM3.write_val,eq,lt],same.trans kind⟩
    · exact ⟨u,by simp [locate,RustM3.write_val,eq,read],kind⟩

theorem RootIndex.mark (h : RootIndex s root) (region : Usize) {t : scope.Scopes}
    (run : scope.deferred.Scopes.mark_used s region = .ok t) : RootIndex t root := by
  let k := core.num.Usize.saturating_sub region 1#usize
  have get : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Bool) s.unused.slice k =
      .ok (s.unused.val[k.val]?,s.unused.slice.set_opt k) := RustM3.update _ _
  dsimp only [k] at get
  unfold scope.deferred.Scopes.mark_used at run
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get] at run
  split at run <;> cases Result.ok_injective run <;> exact h.same rfl rfl rfl

end RustM4.Ownership
