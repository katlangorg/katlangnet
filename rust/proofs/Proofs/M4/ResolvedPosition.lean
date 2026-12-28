import Relations.M4.ResolvedPosition
import Proofs.M4.Iteration
import Proofs.M4.Priority
import Proofs.M4.Transport

/-! The positional check is on the only body row of the first declared
member. The scan starts at zero and consumes the stored pattern list in
order. It can return only the first matching binding. -/

namespace RustM4.Items

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {id : graph.Instance} {i : Usize}

private theorem firstLater {titleAt : graph.Name} {p ps j}
    (no : ¬ names titleAt p) (later : FirstAt titleAt ps j) : FirstAt titleAt (p::ps) (j+1) := by
  obtain ⟨⟨b,atB,yes⟩,earlier⟩ := later
  refine ⟨⟨b,atB,yes⟩,?_⟩
  intro k lt candidate read
  cases k with
  | zero =>
    have eq : p = candidate := Option.some.inj read
    exact eq ▸ no
  | succ k => exact earlier k (by omega) candidate read

private theorem nextPattern {p : graph.Pattern} {it j : Cursor graph.Pattern}
    (next : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter graph.Pattern) it = .ok (some (it.count,p),j))
    (titleAt : graph.Name) [Decidable (names titleAt p)] :
    projection.binding_loop it titleAt =
      if names titleAt p then .ok (some it.count) else projection.binding_loop j titleAt := by
  rw [projection.binding_loop,next,bind_ok,uncurry_apply_pair]
  cases kind : p.kind with
  | Bind b =>
    by_cases hit : b.name = titleAt
    · have yes : names titleAt p := ⟨b,kind,hit⟩
      simp [kind,yes,hit]
    have no : ¬names titleAt p := by simp [names,kind,hit]
    simp [kind,no,hit]
  | Sequence | List | Unpack | Number | Text | Boolean =>
    have no : ¬ names titleAt p := by simp [names,kind]
    simp [kind,no]

theorem binding_position {it : Cursor graph.Pattern} {ps titleAt}
    (tail : Rest it.iter ps) (room : it.count.val + ps.length ≤ Usize.max)
    (run : projection.binding_loop it titleAt = .ok (some i)) :
    ∃ k, i.val = it.count.val + k ∧ FirstAt titleAt ps k := by
  classical
  induction ps generalizing it with
  | nil => rw [projection.binding_loop,last tail,bind_ok,uncurry_apply_pair] at run; cases Result.ok_injective run
  | cons p ps ih =>
    obtain ⟨j,get,rest,step⟩ := RustM4.advance tail room
    rw [nextPattern get] at run
    by_cases hit : names titleAt p
    · simp only [hit,↓reduceIte] at run
      cases Option.some.inj (Result.ok_injective run)
      exact ⟨0,rfl,⟨p,rfl,hit⟩,by simp⟩
    simp only [hit,↓reduceIte] at run
    simp only [List.length_cons] at room
    obtain ⟨k,whereAt,found⟩ := ih rest (by omega) run
    exact ⟨k+1,by omega,firstLater hit found⟩

private theorem selected_head {params : graph.Patterns} {titleAt}
    (h : (Aeneas.Std.bind (graph.Graph.items g params) fun xs =>
      Aeneas.Std.bind (core.slice.Slice.iter xs) fun it =>
      Aeneas.Std.bind (core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter graph.Pattern) it) fun j =>
      projection.binding_loop j titleAt) = .ok (some i)) :
    ∃ v, g.patterns.val[params.val]? = some v ∧ FirstAt titleAt v.val i.val := by
  cases read : g.patterns.val[params.val]? with
  | none => simp [graph.Graph.items,fetch,read] at h
  | some v =>
    have get : graph.Graph.items g params = .ok (alloc.vec.Vec.deref v) := by
      simp [graph.Graph.items,fetch,read]
    rw [get,bind_ok,core.slice.Slice.iter,bind_ok,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at h
    let j : Cursor graph.Pattern := ⟨⟨alloc.vec.Vec.deref v,0⟩,0#usize⟩
    have tail : Rest j.iter v.val := by simp [j,Rest]
    obtain ⟨k,atK,body⟩ := binding_position tail (by simp [j]) h
    simp [j] at atK
    exact ⟨v,rfl,atK.symm ▸ body⟩

theorem selected (h : projection.binding g id = .ok (some i)) : Selected g id i := by
  rw [projection.binding] at h
  obtain ⟨root,read,h⟩ := returned h
  simp only [fetch,deref_val,bind_ok] at h
  cases first : root.properties.val[0]? with
  | none => simp [first] at h
  | some m =>
    simp [first] at h
    obtain ⟨p,member,h⟩ := returned h
    obtain ⟨a,owner,h⟩ := returned h
    obtain ⟨row,output,h⟩ := returned h
    cases row with
    | none => simp at h
    | some row =>
      obtain ⟨rows,atRows,soleRow⟩ := Transport.only_read output
      have singleton : rows.val = [row] := by
        cases xs : rows.val with
        | nil => simp [xs,Transport.sole] at soleRow
        | cons n ns =>
          cases ns with
          | nil => simp [xs,Transport.sole] at soleRow; rw [soleRow]
          | cons => simp [xs,Transport.sole] at soleRow
      obtain ⟨expr,atNode,h⟩ := returned h
      cases term : expr.term <;> simp only [term] at h <;> try cases Result.ok_injective h
      case Parameter titleAt =>
        obtain ⟨v,params,whereAt⟩ := selected_head h
        exact ⟨root,m,p,a,rows,row,expr,v,titleAt,(Admit.body_iff ..).mp read,first,
          (Admit.property_iff ..).mp member,(Admit.body_iff ..).mp owner,atRows,singleton,
          (Admit.expr_iff ..).mp atNode,term,params,whereAt⟩

theorem positions_agree {p bound}
    (read : projection.binding g id = .ok bound) (yes : elaboration.agrees p bound = .ok true) :
    Agrees g id p := by
  cases p with
  | Literal => trivial
  | Call proc _ _ =>
    cases body : proc.body with
    | Constant => simp [Agrees,body]
    | Parameter j =>
      cases bound with
      | none => simp [elaboration.agrees,body] at yes
      | some k =>
        have same : j = k := by simpa [elaboration.agrees,body] using yes
        simpa [Agrees,body,same] using selected read

end RustM4.Items
