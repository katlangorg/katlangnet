import Proofs.M4.Weights

/-! The verdict on a rejected body is stored in every pending row of its
clause, also over an earlier decision. The call always returns. Rows keep
their order and repetitions, and nothing else in the registry changes. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source

private def decided (i : graph.Instance) (v : admission.Verdict) (x : PendingBody) : PendingBody :=
  if x.body = i then {x with refused := some v} else x

private theorem access (v : alloc.vec.Vec PendingBody) (k : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice PendingBody) v.slice k =
      .ok (v.val[k.val]?,v.slice.set_opt k) := RustM3.update v k

/-- The loop with the rows `ys` behind the cursor and `xs` still unread. While
a row is left, the cursor is below the vector bound, so its step is exact. -/
private theorem unread {i : graph.Instance} {v : admission.Verdict} {m : Modules} {k : Usize}
    {ys xs : List PendingBody} (rows : m.deferred.val = ys ++ xs) (pos : k.val = ys.length) :
    ∃ w : alloc.vec.Vec PendingBody, w.val = ys ++ xs.map (decided i v) ∧
      Modules.refuse_loop m i v k = .ok (m.enabled,m.syntax_blocked,m.missing,m.cancelled,
        m.requests,m.sources,m.splices,m.aggregate,m.published,w) := by
  induction xs generalizing m k ys with
  | nil =>
    have past : m.deferred.val[k.val]? = none := by simp [rows,pos]
    refine ⟨m.deferred,by simpa using rows,?_⟩
    rw [Modules.refuse_loop]
    simp [lift,alloc.vec.Vec.deref_mut,access,past,RustM3.Slots.untouched]
  | cons x xs ih =>
    have here : m.deferred.val[k.val]? = some x := by simp [rows,pos]
    have bound := m.deferred.property
    have next : (core.num.Usize.saturating_add k 1#usize).val =
        (ys ++ [decided i v x]).length := by
      rw [Structural.saturated]
      simp [rows] at bound ⊢
      omega
    have written : (RustM3.write m.deferred k (decided i v x)).val =
        (ys ++ [decided i v x]) ++ xs := by
      rw [RustM3.write_val,rows,pos,List.set_append_right _ _ le_rfl]
      simp
    obtain ⟨w,eq,run⟩ :=
      ih (m := {m with deferred := RustM3.write m.deferred k (decided i v x)}) written next
    refine ⟨w,by simpa using eq,?_⟩
    rw [Modules.refuse_loop]
    by_cases same : x.body = i <;>
      simpa [lift,alloc.vec.Vec.deref_mut,access,here,decided,same,RustM3.write] using run

theorem source_clause_refuse (m : Modules) (i : graph.Instance) (v : admission.Verdict) :
    ∃ n, Modules.refuse m i v = .ok n ∧ n = {m with deferred := n.deferred} ∧
      n.deferred.val = m.deferred.val.map (fun x =>
        if x.body = i then {x with refused := some v} else x) := by
  obtain ⟨w,eq,run⟩ := unread (i := i) (v := v) (m := m) (k := 0#usize) (ys := []) rfl rfl
  refine ⟨{m with deferred := w},?_,rfl,eq⟩
  change Aeneas.Std.bind (Modules.refuse_loop m i v 0#usize) _ = _
  rw [run,bind_ok]
  rfl

end RustM4.Clauses
