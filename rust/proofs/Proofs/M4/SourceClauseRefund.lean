import Proofs.M4.SourceClauseForget

/-! A failed selection can refund charges even for a missing owner.
All the input and splice records survive. Only the aggregate and
the import list at the saved owner can change. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.source

private theorem read_source (m : Modules) (u : graph.Unit) :
    ∃ o, Modules.source m u = .ok o := by
  by_cases root : u = 0#usize
  · simp [Modules.source,root]
  simp [Modules.source,root,lift,fetch,RustM3.sub_val]

private theorem refunds (m : Modules) (mark : Attempt) {xs : List Splice} {i : Usize}
    (tail : m.splices.val.drop i.val = xs) (amount : Usize) :
    ∃ total, Modules.refund_loop m mark.owner mark.splices mark.deferred mark.imports amount i =
      .ok (m.enabled,m.syntax_blocked,m.missing,m.cancelled,m.requests,m.sources,
        m.splices,m.deferred,m.aggregate,m.published,total) := by
  induction xs generalizing i amount with
  | nil =>
    have endAt : m.splices.val.length ≤ i.val := List.drop_eq_nil_iff.mp tail
    rw [Modules.refund_loop,fetch,deref_val,List.getElem?_eq_none endAt,bind_ok]
    exact ⟨_,rfl⟩
  | cons x xs ih =>
    have read : m.splices.val[i.val]? = some x := by
      simpa using congrArg List.head? tail
    have low := (List.getElem?_eq_some_iff.mp read).choose
    let j := core.num.Usize.saturating_add i 1#usize
    have next : j.val = i.val + 1 := by
      unfold j
      rw [Structural.saturated]
      exact Nat.min_eq_right (low.trans_le m.splices.property)
    have rest : m.splices.val.drop j.val = xs := by
      rw [next,←List.drop_drop,tail]
      rfl
    rw [Modules.refund_loop,fetch,deref_val,read,bind_ok]
    obtain ⟨stays,test⟩ := lasting m mark x.owner
    obtain ⟨o,get⟩ := read_source m x.unit
    dsimp only
    cases x.cached <;> cases stays <;> cases o <;>
      simp only [test,get,Bool.false_eq_true,↓reduceIte,lift,bind_ok] <;> apply ih rest

theorem refund (m : Modules) (mark : Attempt) :
    ∃ n, Modules.refund m mark = .ok n ∧
      n = {m with sources := n.sources, aggregate := n.aggregate} ∧
      n.aggregate.val ≤ m.aggregate.val ∧ n.sources.val.length = m.sources.val.length ∧
      ∀ k, k + 1 ≠ mark.owner.val → n.sources.val[k]? = m.sources.val[k]? := by
  obtain ⟨amount,run⟩ := refunds m mark (i := mark.splices) rfl 0#usize
  let value := core.num.Usize.saturating_sub m.aggregate amount
  have lower : value.val ≤ m.aggregate.val := by
    simp [value,RustM3.sub_val]
  let i := core.num.Usize.saturating_sub mark.owner 1#usize
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Source)
      m.sources.slice i = .ok (m.sources.val[i.val]?,m.sources.slice.set_opt i) :=
    RustM3.update _ _
  rw [Modules.refund,run,bind_ok]
  by_cases root : mark.owner = 0#usize
  · refine ⟨{m with aggregate := value},?_,rfl,lower,rfl,fun _ _ => rfl⟩
    simp only [Modules.edit,ite_eq_left root,lift,bind_ok,uncurry_apply_pair,value]
  unfold i at access
  simp only [Modules.edit,ite_eq_right root,lift,alloc.vec.Vec.deref_mut,bind_ok,
    uncurry_apply_pair,access]
  cases hit : m.sources.val[(core.num.Usize.saturating_sub mark.owner 1#usize).val]? with
  | none =>
    refine ⟨{m with aggregate := value},?_,rfl,lower,rfl,fun _ _ => rfl⟩
    rw [RustM3.Slots.untouched]
  | some s =>
    obtain ⟨v,prefixCall,_⟩ := saved_prefix graph.Unit.Insts.CoreMarkerCopy s.imports mark.imports
    let entries := RustM3.write m.sources i {s with imports := v}
    refine ⟨{m with sources := entries, aggregate := value},?_,rfl,lower,
      by simp [entries,RustM3.write_val],?_⟩
    · dsimp only
      rw [prefixCall,bind_ok]
      rfl
    intro k other
    have nz : mark.owner.val ≠ 0 := fun h => root (UScalar.eq_of_val_eq h)
    have pos : i.val = mark.owner.val - 1 := by simp [i,RustM3.sub_val]
    have ne : i.val ≠ k := by omega
    simp only [entries,RustM3.write_val,List.getElem?_set_ne ne]

end RustM4.Clauses
