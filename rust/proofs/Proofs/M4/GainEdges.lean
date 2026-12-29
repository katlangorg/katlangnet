import Proofs.M4.GainQueue

/-! Process the outgoing edges in order, preserving each remaining
count. Firing a rule whose conclusion is already known adds no work. -/

namespace RustM4.Propagation

open Aeneas.Std katlang_kernel «structure» gain RustM2

variable {g : Net} {e : Evidence} {ps cs todo : List Usize} {k i : Usize}

def dec (r : Reason) := {r with remaining := core.num.Usize.saturating_sub r.remaining 1#usize}

def paid (e : Evidence) (i : Usize) (r : Reason) : Evidence :=
  {e with reasons := RustM3.write e.reasons i (dec r)}

def fire (e : Evidence) (r : Reason) : Result Evidence :=
  if (dec r).remaining = 0#usize then e.establish r.claim else .ok e

/-- Process exactly one outstanding dependency and preserve the
counter invariant. Zero may enqueue a key only once. -/
theorem State.edge (s : State g e ps cs (i::todo)) (dst : g.dest i = some k) :
    ∃ r z ps' cs', e.reasons.val[i.val]? = some r ∧
      fire (paid e i r) r = .ok z ∧ State g z ps' cs' todo ∧ Keeps e z ∧
      ps'.length + cs'.length = ps.length + cs.length := by
  obtain ⟨r,get,target,n,_⟩ := s.counters i k dst
  have count : (dec r).remaining.val = todo.count i + credits g ps cs i := by
    simp only [dec,RustM3.sub_val,n,List.count_cons_self]
    simp
  have after : Queue g (paid e i r) ps cs :=
    ⟨s.stack,s.ready,s.unique,s.room,s.slots,s.initial,s.sound⟩
  have step : ∃ z ps' cs', fire (paid e i r) r = .ok z ∧ Queue g z ps' cs' ∧
      Keeps e z ∧ z.reasons = (paid e i r).reasons ∧
      ps'.length + cs'.length = ps.length + cs.length ∧
      (∀ a, credits g ps' cs' a = credits g ps cs a) ∧
      (∀ j, j ∈ cs' → j ∈ cs) ∧ ((dec r).remaining.val = 0 → k ∉ cs') := by
    unfold fire
    split
    · rename_i done
      have zero : (dec r).remaining.val = 0 := eqval.mp done
      have forced := s.toQueue.follows dst (by omega)
      obtain ⟨z,ps',cs',yes,q,keep,reasons,len,stable,sub,on⟩ :=
        after.establish (g.outputs dst) forced
      rw [target]
      exact ⟨z,ps',cs',yes,q,keep,reasons,len,stable,sub,fun _ => on⟩
    · rename_i rest
      exact ⟨_,ps,cs,rfl,after,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ => rfl,fun _ h => h,
        fun h => False.elim (rest (eqval.mpr h))⟩
  obtain ⟨z,ps',cs',call,q,keep,reasons,len,stable,sub,on⟩ := step
  refine ⟨r,z,ps',cs',get,call,⟨q,?_⟩,keep,len⟩
  intro a j dest
  rw [reasons]
  simp only [paid,RustM3.write_val]
  by_cases same : i = a
  · subst a
    have eq := Option.some.inj (dest.symm.trans dst)
    subst j
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose]
    exact ⟨dec r,rfl,target,by rw [stable,count],on⟩
  · rw [List.getElem?_set_ne (mt eqval.mpr same)]
    obtain ⟨old,read,claim,balance,finished⟩ := s.counters a j dest
    exact ⟨old,read,claim,by simpa [same,Ne.symm same,stable] using balance,
      fun done mem => finished done (sub j mem)⟩

def spread (e : Evidence) := (e.absent,e.bound,e.rows,e.supplied,e.claims,e.reasons,e.todo,e.ready)

theorem one_edge {c : Claim} {a : Usize} {z : Evidence} {r : Reason}
    (which : e.claims.val[k.val]? = some c)
    (wire : c.dependents.val[a.val]? = some i)
    (reason : e.reasons.val[i.val]? = some r)
    (trigger : fire (paid e i r) r = .ok z) :
    e.propagate_loop0_loop0 k a =
      z.propagate_loop0_loop0 k (core.num.Usize.saturating_add a 1#usize) := by
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Reason)
      e.reasons.slice i = .ok (e.reasons.val[i.val]?,e.reasons.slice.set_opt i) :=
    RustM3.update _ _
  rw [Evidence.propagate_loop0_loop0]
  simp [fetch,which,wire,lift,alloc.vec.Vec.deref_mut,edit,reason]
  change (Aeneas.Std.bind (fire (paid e i r) r) fun s =>
    s.propagate_loop0_loop0 k (core.num.Usize.saturating_add a 1#usize)) = _
  rw [trigger,bind_ok]

/-- The active suffix decreases at every inner step, even for
duplicate dependencies and when the updated target is this key. -/
theorem State.scan (s : State g e ps cs todo) (node : g.node k) {a : Usize}
    (tail : (g.wires k).drop a.val = todo) :
    ∃ z ps' cs', e.propagate_loop0_loop0 k a = .ok (spread z) ∧ State g z ps' cs' [] ∧
      Keeps e z ∧ ps'.length + cs'.length = ps.length + cs.length := by
  induction todo generalizing e ps cs a with
  | nil =>
    obtain ⟨c,read,edges,_⟩ := s.slots k node
    have endAt : c.dependents.val[a.val]? = none := by
      rw [edges,List.getElem?_eq_none (List.drop_eq_nil_iff.mp tail)]
    refine ⟨e,ps,cs,?_,s,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    rw [Evidence.propagate_loop0_loop0]
    simp [fetch,read,endAt,spread]
  | cons i todo ih =>
    obtain ⟨c,read,edges,_⟩ := s.slots k node
    have atKey : (g.wires k)[a.val]? = some i := by
      rw [← List.head?_drop,tail]
      rfl
    have wire : c.dependents.val[a.val]? = some i := edges.symm ▸ atKey
    obtain ⟨j,dst⟩ := Option.isSome_iff_exists.mp (g.inputs (List.mem_of_getElem? atKey)).2
    obtain ⟨r,z,qs,ds,get,step,q,first,size⟩ := s.edge dst
    have limit : a.val < Usize.max :=
      lt_of_lt_of_le (List.getElem?_eq_some_iff.mp wire).choose (by simp)
    have after : (g.wires k).drop (core.num.Usize.saturating_add a 1#usize).val = todo := by
      rw [RustM3.add_val a 1#usize (by simp; omega),← List.drop_drop,tail]
      rfl
    obtain ⟨y,rs,fs,rest,finish,last,len⟩ := ih q after
    exact ⟨y,rs,fs,(one_edge read wire get step).trans rest,finish,first.chain last,len.trans size⟩

end RustM4.Propagation
