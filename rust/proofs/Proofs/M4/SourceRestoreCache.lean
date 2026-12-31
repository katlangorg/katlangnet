import Proofs.M4.Index

/-! Loading a selected clause reuses the modules that earlier loads
completed. The new loader fills its cache in one pass over the prior
sources. Each completed source writes its handle in the slot of its
target. Handles count from one, so the first source has handle one.

An unfinished source, an address without a target and a target without
a slot change nothing. Two sources can share a slot. The later handle
then replaces the earlier one, so a completed source need not stay in
the cache. Every entry was there before the pass or is the handle of a
completed source whose address leads to that slot. The pass needs a
consistent target index and nothing else. The old entries, the flags
and the addresses are arbitrary. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.acquire modules.source

namespace SourceRestoreCache

/-- Handle `u` is a completed source whose address leads to slot `k`. -/
private def Restored (sources : List Source) (targets : scope.Index Target) (k : Nat)
    (u : graph.Unit) : Prop :=
  ∃ (s : Source) (t : Target), u.val ≠ 0 ∧ sources[u.val - 1]? = some s ∧
    s.completed = true ∧ Ownership.Entry targets s.url 0#usize t ∧ t.index.val = k

/-- A write shows only in its own slot. -/
private theorem read_write {α : Type} {v : Vec α} {i : Usize} {x y : α} {k : Nat}
    (read : (RustM3.write v i x).val[k]? = some y) :
    v.val[k]? = some y ∨ i.val = k ∧ x = y := by
  rw [RustM3.write_val,List.getElem?_set] at read
  split at read
  · rename_i here
    split at read
    · exact .inr ⟨here,Option.some.inj read⟩
    · cases read
  · exact .inl read

/-- The counter is the position of the first unread source, so a new
handle names the source that was just read. -/
private theorem scanned {sources : List Source} {targets : scope.Index Target}
    (ok : Ownership.Aligned targets) {it : Cursor Source} {xs : List Source}
    (tail : Rest it.iter xs) (counter : sources.drop it.count.val = xs)
    (room : it.count.val + xs.length ≤ Usize.max) (v : Vec (Option graph.Unit)) :
    ∃ w, Loader.restore_loop it targets v = .ok w ∧ w.val.length = v.val.length ∧
      ∀ k u, w.val[k]? = some (some u) →
        v.val[k]? = some (some u) ∨ Restored sources targets k u := by
  induction xs generalizing it v with
  | nil =>
    rw [Loader.restore_loop,last tail,bind_ok]
    exact ⟨v,rfl,rfl,fun _ _ => .inl⟩
  | cons s xs ih =>
    obtain ⟨j,step,rest,count⟩ := advance tail room
    have here : sources[it.count.val]? = some s := by
      rw [←List.head?_drop,counter,List.head?_cons]
    have after : sources.drop j.count.val = xs := by
      rw [count,←List.tail_drop,counter,List.tail_cons]
    rw [List.length_cons] at room
    have next := ih rest after (by omega)
    rw [Loader.restore_loop,step,bind_ok]
    simp only [uncurry_apply_pair]
    cases done : s.completed with
    | false => simpa only [Bool.false_eq_true,↓reduceIte] using next v
    | true =>
      obtain ⟨o,get,found⟩ := Ownership.indexed ok s.url 0#usize
      simp only [↓reduceIte,get,bind_ok]
      cases o with
      | none => exact next v
      | some t =>
        have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
            (Option graph.Unit)) v.slice t.index =
              .ok (v.val[t.index.val]?,v.slice.set_opt t.index) := RustM3.update _ _
        simp only [lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair]
        cases slot : v.val[t.index.val]? with
        | none => simpa only [RustM3.Slots.untouched] using next v
        | some _ =>
          let unit := core.num.Usize.saturating_add it.count 1#usize
          have handle : unit.val = it.count.val + 1 :=
            RustM3.add_val _ _ (by simp only [UScalar.ofNatCore_val_eq]; omega)
          obtain ⟨w,run,size,origin⟩ := next (RustM3.write v t.index (some unit))
          refine ⟨w,run,by rw [size,RustM3.write_val,List.length_set],fun k u read => ?_⟩
          rcases origin k u read with earlier|later
          · rcases read_write earlier with old|⟨place,same⟩
            · exact .inl old
            cases same
            exact .inr ⟨s,t,by omega,by rwa [handle,Nat.add_sub_cancel],done,
              (found t).mp rfl,place⟩
          · exact .inr later

end SourceRestoreCache

open SourceRestoreCache in
theorem source_restore_cache (l : Loader) (state : Modules) (owner : graph.Unit)
    (ok : Ownership.Aligned l.targets) :
    ∃ cache, Loader.restore l state owner = .ok
      {l with
        cached := cache
        joining := owner
        state := {state with missing := false, cancelled := false, published := false}} ∧
      cache.val.length = l.cached.val.length ∧
      ∀ (k : Nat) (u : graph.Unit), cache.val[k]? = some (some u) →
        l.cached.val[k]? = some (some u) ∨
        ∃ (s : Source) (t : Target), u.val ≠ 0 ∧ state.sources.val[u.val - 1]? = some s ∧
          s.completed = true ∧ Ownership.Entry l.targets s.url 0#usize t ∧ t.index.val = k := by
  obtain ⟨cache,run,size,origin⟩ := scanned (sources := state.sources.val) ok
    (it := ⟨⟨alloc.vec.Vec.deref state.sources,0⟩,0#usize⟩) (rest_start _) (by simp)
    (by simp) l.cached
  refine ⟨cache,(bind_ok _ _).trans ((bind_ok _ _).trans ?_),size,origin⟩
  rw [run,bind_ok]

end RustM4.Clauses
