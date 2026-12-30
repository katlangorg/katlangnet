import Proofs.M4.FlagHolders
import Proofs.M4.AbsentEvents

/-! Inspect a possible load holder using the checked addresses of
its inputs, opens and output. Only a singleton output needs the
callee test. The unused-region update accepts a missing slot. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred Configured.Absent

variable {g : graph.Graph} {s : scope.Scopes} {m : graph.Member}

private theorem single (links : Edges g) {id : graph.Rows} (inside : id.val < g.rows.val.length) :
    ∃ choice, graph.Graph.only g id = .ok choice ∧
      ∀ n ∈ choice, n.val < g.nodes.val.length := by
  obtain ⟨xs,get⟩ := element inside
  have access : graph.Graph.bundle_items g id = .ok (alloc.vec.Vec.deref xs) := by
    simp [graph.Graph.bundle_items,fetch,get]
  simp only [graph.Graph.only,access,bind_ok]
  split
  · simp only [fetch,deref_val,bind_ok]
    cases first : xs.val[(0#usize).val]? with
    | none => exact ⟨none,rfl,by simp⟩
    | some n =>
      refine ⟨some n,rfl,?_⟩
      simpa using links.rows xs (List.mem_of_getElem? get) n (List.mem_of_getElem? first)
  exact ⟨none,rfl,by simp⟩

theorem holding (links : Edges g) (safe : Readable g) (d : graph.Name) {p}
    (member : g.members.val[m.val]? = some p) :
    ∃ b, modules.discover.holder g m d = .ok b := by
  obtain ⟨a,atBody⟩ := element (links.members p (List.mem_of_getElem? member))
  obtain ⟨opens,output,params,_⟩ := links.entries a (List.mem_of_getElem? atBody)
  obtain ⟨_,stored⟩ := element params
  obtain ⟨_,op⟩ := element opens
  obtain ⟨choice,one,valid⟩ := single links output
  rw [modules.discover.holder,(Admit.property_iff ..).mpr member,bind_ok,
    modules.discover.holding,(Admit.body_iff ..).mpr atBody,bind_ok]
  cases a.kind
  case Inferred =>
    simp only [bind_ok,↓reduceIte,graph.Graph.items,graph.Graph.bundle_items,fetch,
      deref_val,stored,op,core.slice.Slice.is_empty,alloc.vec.Vec.is_empty,
      alloc.vec.Vec.length,one]
    split
    · split
      · split
        · split
          · cases choice with
            | none => exact ⟨_,rfl⟩
            | some n =>
              obtain ⟨o,run⟩ := decide_load d safe (valid n rfl)
              simp only [run,bind_ok]
              split <;> exact ⟨_,rfl⟩
          · exact ⟨_,rfl⟩
        · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  all_goals simp

theorem mark_used (s : scope.Scopes) (region : Usize) :
    ∃ v, Scopes.mark_used s region = .ok {s with unused := v} := by
  let k := core.num.Usize.saturating_sub region 1#usize
  have get : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Bool) s.unused.slice k =
      .ok (s.unused.val[k.val]?,s.unused.slice.set_opt k) := RustM3.update _ _
  dsimp only [k] at get
  simp only [Scopes.mark_used,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get]
  split <;> exact ⟨_,rfl⟩

end RustM4.FixedMiss
