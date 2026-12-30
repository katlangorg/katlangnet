import Proofs.M4.FixedLists
import Proofs.M4.BillStart

/-! The final MOD-10 scan reads each pending parent's flag before
the child's. Enrollment appends one fresh position. No earlier
lexical parent can point to that formerly vacant position. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership

variable {g : graph.Graph} {s t : scope.Scopes} {xs : List graph.Instance}
  {p : prelude.Prelude} {i : graph.Instance}

theorem FlagOrder.transfer (old : FlagOrder g s xs)
    (len : t.levels.val.length = s.levels.val.length)
    (same : ∀ k ∈ xs, outgoing t.levels.val k = outgoing s.levels.val k) :
    FlagOrder g t xs := by
  induction old with
  | nil => exact .nil
  | @cons k l a rest level body fresh before _ ih =>
    have low : k.val < t.levels.val.length :=
      by rw [len]; exact (List.getElem?_eq_some_iff.mp level).choose
    have read := List.getElem?_eq_getElem low
    refine .cons read body fresh ?_ (ih fun j mem => same j (List.mem_cons_of_mem k mem))
    intro j edge
    have prior := same k (List.mem_cons_self ..)
    simp [outgoing,level,low] at prior
    exact ⟨(before j (prior.symm.trans edge)).1,by
      rw [len]; exact (before j (prior.symm.trans edge)).2⟩

theorem FlagOrder.append (old : FlagOrder g s xs) (last : FlagOrder g s [i])
    (fresh : i ∉ xs) (unused : ∀ k ∈ xs, outgoing s.levels.val k ≠ some i) :
    FlagOrder g s (xs ++ [i]) := by
  induction old with
  | nil => exact last
  | @cons k l a rest level body once before _ ih =>
    simp only [List.mem_cons,not_or] at fresh
    refine .cons level body (by simp [once,Ne.symm fresh.1]) ?_
      (ih fresh.2 fun j mem => unused j (List.mem_cons_of_mem k mem))
    intro j edge
    obtain ⟨outside,bound⟩ := before j edge
    have ne : j ≠ i := by
      rintro rfl
      exact unused k (List.mem_cons_self ..) (by simp [outgoing,level,edge])
    simp only [List.mem_cons,not_or] at outside
    exact ⟨by simp [outside.1,outside.2,ne],bound⟩

theorem parent_unchanged {ls : Vertices} {index : graph.Instance} {a b : scope.Level}
    (read : ls[index.val]? = some a) (parent : b.parent = a.parent) (k : graph.Instance) :
    outgoing (ls.set index.val b) k = outgoing ls k := by
  by_cases eq : index.val = k.val
  · have low := (List.getElem?_eq_some_iff.mp read).choose
    simp [outgoing,←eq,low,(List.getElem?_eq_some_iff.mp read).choose_spec,parent]
  simp [outgoing,eq]

theorem FlagOrder.attach {n : graph.Node} {r : scope.Occurrence} {l}
    (old : FlagOrder g s s.order.val) (here : s.levels.val[r.owner.val]? = some l)
    (record : Attached s n r l t) : FlagOrder g t t.order.val := by
  obtain ⟨v,_,set⟩ := record.levels
  rw [record.order]
  apply old.transfer (by simp [set])
  intro k _
  rw [set]
  exact parent_unchanged (b := {l with occurrences := v}) here rfl k

theorem FlagOrder.enter {e : scope.Entry} {a l outer ts jobs} {h : Height}
    (old : FlagOrder g s s.order.val) (paid : Paid g p s) (ok : Forest s.levels.val h)
    (slot : Fresh g s e a l outer ts) (placed : hasParent s (lexical p e a))
    (registered : Enrolled g p s e a l outer t jobs) :
    FlagOrder g t t.order.val := by
  have fresh : e.body ∉ s.order.val := fun hit => paid.fresh slot.level slot.unset
    (by simp only [charged]; exact .tail _ (.tail _ (List.mem_map.mpr ⟨_,hit,rfl⟩)))
  have empty : ¬hasParent s e.body := by
    rintro ⟨v,read,used⟩
    cases Option.some.inj (read.symm.trans slot.level)
    exact used slot.unset
  obtain ⟨v,k,cs,_,_,set,_⟩ := registered.placed
  let first := layer l e a p v k s.earlier outer t.order
  have apart : e.body.val ≠ (container s e).val :=
    fun eq => slot.separate (UScalar.eq_of_val_eq eq)
  have atOuter : (s.levels.val.set e.body.val first)[(container s e).val]? = some outer := by
    simp [apart,slot.ancestor]
  have len : t.levels.val.length = s.levels.val.length := by simp [set]
  have same : ∀ j ∈ s.order.val, outgoing t.levels.val j = outgoing s.levels.val j := by
    intro j mem
    have ne : e.body.val ≠ j.val := fun eq => fresh ((UScalar.eq_of_val_eq eq).symm ▸ mem)
    rw [set,parent_unchanged (b := {outer with children := cs}) atOuter rfl]
    simp [outgoing,ne]
  rw [registered.order]
  refine (old.transfer len same).append ?_ fresh ?_
  · have low := (List.getElem?_eq_some_iff.mp slot.level).choose
    have now : t.levels.val[e.body.val]? = some first := by
      simp [set,first,Ne.symm apart,low]
    refine .cons now slot.body (by simp) ?_ .nil
    intro j hit
    have eq : lexical p e a = j := Option.some.inj hit
    subst j
    have ne : lexical p e a ≠ e.body := fun eq => empty (eq ▸ placed)
    obtain ⟨_,read,_⟩ := placed
    exact ⟨by simp [ne],by rw [len]; exact (List.getElem?_eq_some_iff.mp read).choose⟩
  intro j mem edge
  rw [same _ mem] at edge
  exact empty (seen.mpr (ok j e.body edge).1)

theorem FlagOrder.traversal {jobs rest} {base math}
    (start : Initial s g p base math) (data : Outer g p base math)
    (trace : Prefix g p s jobs t rest) : FlagOrder g t t.order.val := by
  induction trace with
  | refl => rw [start.order]; exact .nil
  | next prefixTrace event ih =>
    obtain ⟨_,_,tree⟩ := prefixTrace.traversal (start.ordered data).2
    cases event with
    | shared | present | last | child => exact ih
    | occurrence _ _ here _ record => exact ih.attach here record
    | openLevel slot placed added =>
      exact ih.enter (prefixTrace.paid (start.paid data)) tree slot placed added

end RustM4.FixedMiss
