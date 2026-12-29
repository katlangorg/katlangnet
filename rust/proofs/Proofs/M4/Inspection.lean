import Relations.M4.Inspection
import Proofs.M4.RootUpdate

/-! A successful edit of a level can change only the three flags.
In particular its position, occurrence list, parent and ingress survive. -/

namespace RustM4.Ownership.Deferred

open Aeneas.Std katlang_kernel

variable {s t u : scope.Scopes} {g : graph.Graph} {id : graph.Instance}

theorem Preserved.refl (s : scope.Scopes) : Preserved s s :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Preserved.aux (h : Preserved s t)
    (same : u = {t with unused := u.unused, module_reads := u.module_reads}) :
    Preserved s u := by
  rw [same]
  exact ⟨h.properties,h.captures,h.indexed,h.inferred,h.sites,h.order,h.regions,h.earlier,
    h.start,h.excluded,h.levels⟩

theorem Preserved.mark (h : Preserved s t) (region : Usize)
    (run : scope.deferred.Scopes.mark_used t region = .ok u) : Preserved s u := by
  let k := core.num.Usize.saturating_sub region 1#usize
  have get : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Bool) t.unused.slice k =
      .ok (t.unused.val[k.val]?,t.unused.slice.set_opt k) := RustM3.update _ _
  dsimp only [k] at get
  unfold scope.deferred.Scopes.mark_used at run
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get] at run
  split at run <;> cases Result.ok_injective run <;> exact h.aux rfl

theorem Preserved.edit (h : Preserved s t) {l : scope.Level} {back : scope.Level → scope.Scopes}
    (run : scope.Scopes.edit t id = .ok (l,back))
    (v : scope.Level) (same : permanent v = permanent l) : Preserved s (back v) := by
  cases atId : t.levels.val[id.val]? with
  | none =>
    have get : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice scope.Level) t.levels.slice id =
        .ok (t.levels.val[id.val]?,t.levels.slice.set_opt id) := RustM3.update _ _
    simp [scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,get,atId] at run
  | some a =>
    cases Result.ok_injective (run.symm.trans (Ownership.edit atId))
    refine ⟨h.properties,h.captures,h.indexed,h.inferred,h.sites,h.order,h.regions,
      h.earlier,h.start,h.excluded,Eq.trans ?_ h.levels⟩
    obtain ⟨lt,read⟩ := List.getElem?_eq_some_iff.mp atId
    simp only [locate,RustM3.write_val,List.map_set,same,← read]
    have bound : id.val < (t.levels.val.map permanent).length := by simpa using lt
    rw [← List.getElem_map permanent (h := bound),List.set_getElem_self]

theorem Preserved.root (h : Preserved s t) (r : RootIndex s id) : RootIndex t id := by
  refine ⟨⟨by rw [h.order]; exact r.head,?_⟩,by rw [h.captures]; exact r.index⟩
  obtain ⟨l,atId,root⟩ := r.level
  have hit := congrArg (fun xs : List scope.Level => xs[id.val]?) h.levels
  simp only [List.getElem?_map,atId,Option.map_some] at hit
  cases read : t.levels.val[id.val]? with
  | none => simp [read] at hit
  | some v =>
    rw [read,Option.map_some] at hit
    exact ⟨v,rfl,(congrArg scope.Level.ingress (Option.some.inj hit)).trans root⟩

theorem Preserved.directory (h : Preserved s t) (old : Directory g s) : Directory g t := by
  simpa only [Directory,Recorded,h.indexed,h.captures] using old

private theorem match_levels {xs ys : List scope.Level}
    (eq : ys.map permanent = xs.map permanent) :
    List.Forall₂ (fun old now : scope.Level =>
      now = {old with
        reaches := now.reaches
        opens_module := now.opens_module
        fixed_list := now.fixed_list}) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact .nil | contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      refine .cons ?_ (ih tail)
      exact congrArg (fun l : scope.Level =>
        {l with reaches := b.reaches, opens_module := b.opens_module, fixed_list := b.fixed_list}) head

theorem Preserved.flags (h : Preserved s t) :
    List.Forall₂ (fun old now : scope.Level =>
      now = {old with
        reaches := now.reaches
        opens_module := now.opens_module
        fixed_list := now.fixed_list}) s.levels.val t.levels.val :=
  match_levels h.levels

end RustM4.Ownership.Deferred
