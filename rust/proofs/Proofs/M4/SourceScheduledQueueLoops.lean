import Proofs.Frames
import Proofs.M4.Index

/-! Build the solver's first queue. One pass allocates an empty listener
row and a clear flag per scheduled position. The next offers each
position in order. An offer is dropped when the serial does not pass
`earlier`, when its seat has no flag, or when the flag is already set.
The entries stay a sublist of the positions read so far, which leaves
room for the next push. Nothing here needs distinct serials. -/

namespace RustM4.Configured.SourceScheduledQueue

open Aeneas.Std katlang_kernel RustM2 Ownership

variable {s : scope.Scopes} {i : graph.Instance} {l : scope.Level}

/-- Every listed handle addresses a stored level. -/
def Stored (s : scope.Scopes) (xs : List graph.Instance) : Prop :=
  ∀ i ∈ xs, ∃ l, s.levels.val[i.val]? = some l

private theorem level (read : s.levels.val[i.val]? = some l) :
    scope.Scopes.level s i = .ok l := by simp [scope.Scopes.level,fetch,read]

private theorem place (read : s.levels.val[i.val]? = some l) :
    ∃ k, scope.Scopes.place s i = .ok k := by
  unfold scope.Scopes.place
  rw [level read,bind_ok]
  simp only [lift,bind_ok]
  split <;> exact ⟨_,rfl⟩

private theorem total {it : Iter graph.Instance} {xs : List graph.Instance}
    (tail : Rest it xs) (stored : Stored s xs) (sum : Usize) :
    ∃ n, scope.Scopes.fresh_loop it s.levels s.order s.earlier s.start s.regions s.unused s.sites
      s.properties s.captures s.inferred s.excluded s.indexed s.module_reads sum = .ok n := by
  induction xs generalizing it sum with
  | nil =>
    rw [scope.Scopes.fresh_loop,exhausted tail,bind_ok]
    exact ⟨_,rfl⟩
  | cons i xs ih =>
    obtain ⟨next,step,rest⟩ := more tail
    obtain ⟨l,read⟩ := stored i List.mem_cons_self
    rw [scope.Scopes.fresh_loop,step,bind_ok]
    simp only [uncurry_apply_pair]
    rw [level read,bind_ok]
    simp only [lift,bind_ok]
    exact ih rest (fun j mem => stored j (List.mem_cons_of_mem i mem)) _

theorem fresh (stored : Stored s s.order.val) : ∃ n, scope.Scopes.fresh s = .ok n := by
  unfold scope.Scopes.fresh
  simp only [core.slice.Slice.iter,bind_ok]
  exact total (by simp [Rest]) stored 0#usize

private theorem blanks {it : Iter graph.Instance} {xs : List graph.Instance} (tail : Rest it xs)
    {rows : Vec (Vec graph.Instance)} {flags : Vec Bool} {k : Nat}
    (blank : rows.val = List.replicate k (alloc.vec.Vec.new graph.Instance))
    (size : flags.val.length = k) (room : k + xs.length ≤ Usize.max) :
    ∃ v w, «structure».solve.Queue.new_loop0 it rows flags = .ok (v,w) ∧
      v.val = List.replicate (k + xs.length) (alloc.vec.Vec.new graph.Instance) ∧
      w.val.length = k + xs.length := by
  induction xs generalizing it rows flags k with
  | nil =>
    rw [«structure».solve.Queue.new_loop0,exhausted tail,bind_ok]
    exact ⟨_,_,rfl,blank,size⟩
  | cons i xs ih =>
    simp only [List.length_cons] at room ⊢
    obtain ⟨next,step,rest⟩ := more tail
    obtain ⟨v,left,add⟩ := RustM2.push rows (alloc.vec.Vec.new graph.Instance)
      (by simp only [blank,List.length_replicate]; omega)
    obtain ⟨w,right,grow⟩ := RustM2.push flags false (by omega)
    rw [«structure».solve.Queue.new_loop0,step,bind_ok]
    simp only [uncurry_apply_pair,left,right,bind_ok]
    rw [show k + (xs.length + 1) = k + 1 + xs.length by omega]
    exact ih rest (by rw [add,blank,List.replicate_succ']) (by simp [grow,size]) (by omega)

/-- One offer adds at most this handle. Every outcome keeps the number of
flags, the cursor, the listeners and the registrations. -/
theorem schedule (q : «structure».solve.Queue) (read : s.levels.val[i.val]? = some l)
    (room : q.entries.val.length < Usize.max) :
    ∃ r, «structure».solve.Queue.schedule q s i = .ok r ∧
      (r.entries.val = q.entries.val ∨ r.entries.val = q.entries.val ++ [i]) ∧
      r.waiting.val.length = q.waiting.val.length ∧
      r.cursor = q.cursor ∧ r.listeners = q.listeners ∧ r.registered = q.registered := by
  obtain ⟨seat,found⟩ := place read
  unfold «structure».solve.Queue.schedule
  rw [found,bind_ok]
  cases seat with
  | none => exact ⟨q,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩
  | some k =>
    have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        q.waiting.slice k = .ok (q.waiting.val[k.val]?,q.waiting.slice.set_opt k) :=
      RustM3.update _ _
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair]
    rw [edit,bind_ok]
    cases q.waiting.val[k.val]? with
    | none =>
      exact ⟨q,by simp [RustM3.Slots.untouched],.inl rfl,rfl,rfl,rfl,rfl⟩
    | some b =>
      cases b with
      | true =>
        exact ⟨{q with waiting := RustM3.write q.waiting k true},by simp [RustM3.write],
          .inl rfl,by simp [RustM3.write_val],rfl,rfl,rfl⟩
      | false =>
        obtain ⟨v,push,add⟩ := RustM2.push q.entries i room
        exact ⟨{q with entries := v, waiting := RustM3.write q.waiting k true},
          by simp [push,RustM3.write],.inr add,by simp [RustM3.write_val],rfl,rfl,rfl⟩

private theorem offers {it : Iter graph.Instance} {xs seen : List graph.Instance}
    (tail : Rest it xs) (stored : Stored s xs) {q : «structure».solve.Queue}
    (kept : q.entries.val.Sublist seen) (room : seen.length + xs.length ≤ Usize.max) :
    ∃ r, «structure».solve.Queue.new_loop1 it s.levels s.order s.earlier s.start s.regions s.unused
        s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads q = .ok r ∧
      r.entries.val.Sublist (seen ++ xs) ∧ r.waiting.val.length = q.waiting.val.length ∧
      r.cursor = q.cursor ∧ r.listeners = q.listeners ∧ r.registered = q.registered := by
  induction xs generalizing it seen q with
  | nil =>
    rw [«structure».solve.Queue.new_loop1,exhausted tail,bind_ok]
    exact ⟨q,rfl,by simpa using kept,rfl,rfl,rfl,rfl⟩
  | cons i xs ih =>
    simp only [List.length_cons] at room
    obtain ⟨next,step,rest⟩ := more tail
    obtain ⟨l,read⟩ := stored i List.mem_cons_self
    obtain ⟨r,run,entries,size,cursor,rows,index⟩ :=
      schedule q read (by have := kept.length_le; omega)
    have grown : r.entries.val.Sublist (seen ++ [i]) := by
      rcases entries with same | add
      · rw [same]
        exact kept.trans (List.sublist_append_left seen [i])
      rw [add]
      exact kept.append (List.Sublist.refl [i])
    obtain ⟨z,finish,all,flags,pos,held,keys⟩ :=
      ih rest (fun j mem => stored j (List.mem_cons_of_mem i mem)) grown (by simp; omega)
    rw [«structure».solve.Queue.new_loop1,step,bind_ok]
    simp only [uncurry_apply_pair]
    rw [run,bind_ok,finish]
    exact ⟨z,rfl,by simpa using all,flags.trans size,pos.trans cursor,held.trans rows,
      keys.trans index⟩

/-- Construction returns on any order whose handles are stored. -/
theorem created (stored : Stored s s.order.val) :
    ∃ q, «structure».solve.Queue.new s = .ok q ∧
      q.cursor = 0#usize ∧ q.entries.val.Sublist s.order.val ∧
      q.waiting.val.length = s.order.val.length ∧
      q.listeners.val = List.replicate s.order.val.length (alloc.vec.Vec.new graph.Instance) ∧
      Aligned q.registered ∧ q.registered.entries.val = [] := by
  have start : Rest ⟨alloc.vec.Vec.deref s.order,0⟩ s.order.val := by simp [Rest]
  have room := s.order.property
  obtain ⟨rows,flags,first,blank,size⟩ := blanks start
    (rows := alloc.vec.Vec.new _) (flags := alloc.vec.Vec.new _) (k := 0) rfl rfl (by omega)
  obtain ⟨index,make,aligned,vacant,_⟩ := Ownership.empty Unit
  obtain ⟨q,second,entries,waiting,cursor,listeners,registered⟩ := offers (seen := [])
    (q := ⟨alloc.vec.Vec.new _,flags,0#usize,rows,index⟩) start stored (by simp) (by simp)
  refine ⟨q,?_,cursor,entries,?_,?_,by rwa [registered],by rwa [registered]⟩
  · unfold «structure».solve.Queue.new
    simp only [core.slice.Slice.iter,bind_ok]
    rw [first,bind_ok]
    simp only [uncurry_apply_pair]
    rw [make,bind_ok,second]
  · rw [waiting,size,Nat.zero_add]
  · rw [listeners,blank,Nat.zero_add]

end RustM4.Configured.SourceScheduledQueue
