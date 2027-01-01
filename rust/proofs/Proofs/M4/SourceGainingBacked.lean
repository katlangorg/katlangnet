import Proofs.M4.SourceGainingIndex
import Proofs.M4.Weights

/-! The state of the evidence. Its four tables name stored claims. Every
claim, every reason, every entry of a list of dependents and every open
question was paid for, so the storage of the meter bounds their numbers. A
claim waits in `ready` at most once, because only a claim that is not fixed
yet goes there. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- The claims that are not fixed yet. -/
def loose (cs : List «structure».gain.Claim) : Nat := total (fun c => if c.fixed then 0 else 1) cs

/-- The evidence `e` after `b` paid entries. The questions `ts` are open, and
the claims `rs` wait for their propagation. -/
structure Backed (g : graph.Graph) (b : Nat) (e : «structure».gain.Evidence)
    (ts : List (Usize × «structure».gain.Check)) (rs : List Usize) : Prop where
  absent : Table e.absent e.claims.val.length
  bound : Table e.bound e.claims.val.length
  rows : Table e.rows e.claims.val.length
  supplied : Table e.supplied e.claims.val.length
  claims : e.claims.val.length ≤ b
  reasons : e.reasons.val.length ≤ b
  dependents : ∀ c ∈ e.claims.val, c.dependents.val.length ≤ b
  todo : RustM4.Stack e.todo ts
  asked : ts.length ≤ b ∧ ∀ t ∈ ts, Asked g t.2
  ready : RustM4.Stack e.ready rs
  once : rs.length + loose e.claims.val ≤ b

variable {g : graph.Graph} {b : Nat} {e : «structure».gain.Evidence}
  {ts : List (Usize × «structure».gain.Check)} {rs : List Usize}

theorem Backed.weaken (h : Backed g b e ts rs) {c : Nat} (le : b ≤ c) : Backed g c e ts rs :=
  ⟨h.absent,h.bound,h.rows,h.supplied,h.claims.trans le,h.reasons.trans le,
    fun x hit => (h.dependents x hit).trans le,h.todo,⟨h.asked.1.trans le,h.asked.2⟩,h.ready,
    h.once.trans le⟩

theorem Backed.new (g : graph.Graph) :
    ∃ e, «structure».gain.Evidence.new = .ok e ∧ Backed g 0 e [] [] := by
  obtain ⟨t,one,table⟩ := Table.empty
  obtain ⟨p,two,todo⟩ := RustM4.Stack.fresh (Usize × «structure».gain.Check)
  obtain ⟨q,three,ready⟩ := RustM4.Stack.fresh Usize
  unfold «structure».gain.Evidence.new
  rw [one,bind_ok,two,bind_ok,three,bind_ok]
  exact ⟨_,rfl,by simpa using table,by simpa using table,by simpa using table,by simpa using table,
    by simp,by simp,by simp,todo,by simp,ready,by simp [loose,total]⟩

private theorem interns {t : scope.Index Usize} {n : Nat} (h : Table t n) (room : n < Usize.max)
    (i j next : Usize) (at_ : next.val = n) :
    ∃ k w, «structure».gain.intern t i j next = .ok (k,w) ∧
      (k = next ∧ Table w (n+1) ∨ k.val < n ∧ w = t) := by
  obtain ⟨o,get,low⟩ := h.get i j
  unfold «structure».gain.intern
  rw [get,bind_ok]
  cases o with
  | some k => exact ⟨k,t,rfl,.inr ⟨low k rfl,rfl⟩⟩
  | none =>
    obtain ⟨fresh,w,put,good,_,law⟩ := Ownership.insert h.aligned i j next (h.size.trans_lt room)
    dsimp only
    rw [put,bind_ok]
    refine ⟨next,w,rfl,.inl ⟨rfl,good,?_,?_⟩⟩
    · have := h.size
      split at law
      · rw [law.1,List.length_append,List.length_singleton]
        omega
      · rw [law]
        omega
    · intro x hit
      split at law
      · rw [law.1] at hit
        rcases List.mem_append.mp hit with hit | hit
        · exact (h.low x hit).trans (Nat.lt_succ_self _)
        · rw [List.mem_singleton.mp hit,at_]
          exact Nat.lt_succ_self _
      · rw [law] at hit
        exact (h.low x hit).trans (Nat.lt_succ_self _)

/-- A new question gets a claim and waits. A known one has its claim. -/
theorem Backed.ask (h : Backed g b e ts rs) (room : b < Usize.max) {c : «structure».gain.Check}
    (ok : Asked g c) : ∃ i u us, «structure».gain.Evidence.ask e c = .ok (i,u) ∧
      Backed g (b+1) u us rs ∧ (∀ x ∈ u.claims.val, x.dependents.val.length ≤ b) ∧
      i.val < u.claims.val.length ∧ us.length ≤ ts.length + 1 := by
  have small : e.claims.val.length < Usize.max := h.claims.trans_lt room
  have len : (alloc.vec.Vec.len e.claims).val = e.claims.val.length := by simp
  have more := h.weaken (Nat.le_succ b)
  have fresh : ∀ absent bound rows supplied, Table absent (e.claims.val.length+1) →
      Table bound (e.claims.val.length+1) → Table rows (e.claims.val.length+1) →
      Table supplied (e.claims.val.length+1) →
      ∃ v, alloc.vec.Vec.push e.claims ⟨false,alloc.vec.Vec.new Usize⟩ = .ok v ∧
      ∃ q, walk.Pending.push e.todo (alloc.vec.Vec.len e.claims,c) = .ok q ∧
        Backed g (b+1) {e with
          absent := absent, bound := bound, rows := rows, supplied := supplied,
          claims := v, todo := q} ((alloc.vec.Vec.len e.claims,c)::ts) rs ∧
        (∀ x ∈ v.val, x.dependents.val.length ≤ b) ∧
        (alloc.vec.Vec.len e.claims).val < v.val.length := by
    intro absent bound rows supplied one two three four
    obtain ⟨v,push,eq⟩ := RustM2.push e.claims ⟨false,alloc.vec.Vec.new Usize⟩ small
    obtain ⟨q,put,pile⟩ := h.todo.push (alloc.vec.Vec.len e.claims,c) (h.asked.1.trans_lt room)
    have size : v.val.length = e.claims.val.length + 1 := by rw [eq]; simp
    have short : ∀ x ∈ v.val, x.dependents.val.length ≤ b := by
      intro x hit
      rw [eq] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact h.dependents x hit
      · rw [List.mem_singleton.mp hit]
        simp
    refine ⟨v,push,q,put,⟨?_,?_,?_,?_,?_,more.reasons,
      fun x hit => (short x hit).trans (Nat.le_succ b),pile,?_,h.ready,?_⟩,short,?_⟩
    · exact size ▸ one
    · exact size ▸ two
    · exact size ▸ three
    · exact size ▸ four
    · have := h.claims
      dsimp only
      omega
    · refine ⟨Nat.succ_le_succ h.asked.1,fun t hit => ?_⟩
      rcases List.mem_cons.mp hit with rfl | hit
      · exact ok
      · exact h.asked.2 t hit
    · have := h.once
      dsimp only
      rw [eq]
      simp only [loose,total,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Bool.false_eq_true,↓reduceIte] at this ⊢
      omega
    · rw [len,size]
      exact Nat.lt_succ_self _
  have known : ∀ i : Usize, i.val < e.claims.val.length → i ≠ alloc.vec.Vec.len e.claims := by
    intro i low same
    rw [same,len] at low
    exact Nat.lt_irrefl _ low
  have wide := fun {t} (x : Table t e.claims.val.length) => x.weaken (Nat.le_succ _)
  unfold «structure».gain.Evidence.ask
  dsimp only
  cases c with
  | Absent i k =>
    obtain ⟨j,w,run,way⟩ := interns h.absent small i k _ len
    dsimp only
    rw [run,bind_ok]
    simp only [uncurry_apply_pair,bind_ok]
    rcases way with ⟨rfl,table⟩ | ⟨low,rfl⟩
    · obtain ⟨v,push,q,put,good,short,inside⟩ := fresh w e.bound e.rows e.supplied table
        (wide h.bound) (wide h.rows) (wide h.supplied)
      simp only [↓reduceIte,push,put,bind_ok]
      exact ⟨_,_,_,rfl,good,short,inside,le_rfl⟩
    · simp only [known j low,↓reduceIte]
      exact ⟨_,_,_,rfl,more,h.dependents,low,Nat.le_succ _⟩
  | Bound i k =>
    obtain ⟨j,w,run,way⟩ := interns h.bound small i k _ len
    dsimp only
    rw [run,bind_ok]
    simp only [uncurry_apply_pair,bind_ok]
    rcases way with ⟨rfl,table⟩ | ⟨low,rfl⟩
    · obtain ⟨v,push,q,put,good,short,inside⟩ := fresh e.absent w e.rows e.supplied (wide h.absent)
        table (wide h.rows) (wide h.supplied)
      simp only [↓reduceIte,push,put,bind_ok]
      exact ⟨_,_,_,rfl,good,short,inside,le_rfl⟩
    · simp only [known j low,↓reduceIte]
      exact ⟨_,_,_,rfl,more,h.dependents,low,Nat.le_succ _⟩
  | Row i =>
    obtain ⟨j,w,run,way⟩ := interns h.rows small i 0#usize _ len
    dsimp only
    rw [run,bind_ok]
    simp only [uncurry_apply_pair,bind_ok]
    rcases way with ⟨rfl,table⟩ | ⟨low,rfl⟩
    · obtain ⟨v,push,q,put,good,short,inside⟩ := fresh e.absent e.bound w e.supplied (wide h.absent)
        (wide h.bound) table (wide h.supplied)
      simp only [↓reduceIte,push,put,bind_ok]
      exact ⟨_,_,_,rfl,good,short,inside,le_rfl⟩
    · simp only [known j low,↓reduceIte]
      exact ⟨_,_,_,rfl,more,h.dependents,low,Nat.le_succ _⟩
  | Supplied i k =>
    obtain ⟨j,w,run,way⟩ := interns h.supplied small i k _ len
    dsimp only
    rw [run,bind_ok]
    simp only [uncurry_apply_pair,bind_ok]
    rcases way with ⟨rfl,table⟩ | ⟨low,rfl⟩
    · obtain ⟨v,push,q,put,good,short,inside⟩ := fresh e.absent e.bound e.rows w (wide h.absent)
        (wide h.bound) (wide h.rows) table
      simp only [↓reduceIte,push,put,bind_ok]
      exact ⟨_,_,_,rfl,good,short,inside,le_rfl⟩
    · simp only [known j low,↓reduceIte]
      exact ⟨_,_,_,rfl,more,h.dependents,low,Nat.le_succ _⟩

private theorem kept {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (read : v.val[i.val]? = some x) : RustM3.write v i x = v := by
  apply alloc.vec.Vec.ext
  rw [RustM3.write_val]
  apply List.ext_getElem?
  intro j
  by_cases same : i.val = j
  · subst same
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose,read]
  · exact List.getElem?_set_ne same

/-- Replacing one claim keeps the tables, the questions and the sizes. -/
private theorem Backed.edited (h : Backed g b e ts rs) {i : Usize} {new : «structure».gain.Claim}
    {us : List Usize} {q : walk.Pending Usize} (pile : RustM4.Stack q us)
    (size : new.dependents.val.length ≤ b)
    (once : us.length + loose (e.claims.val.set i.val new) ≤ b) :
    Backed g b {e with claims := RustM3.write e.claims i new, ready := q} ts us := by
  have len : (RustM3.write e.claims i new).val.length = e.claims.val.length := by
    rw [RustM3.write_val,List.length_set]
  refine ⟨len ▸ h.absent,len ▸ h.bound,len ▸ h.rows,len ▸ h.supplied,len ▸ h.claims,
    h.reasons,fun x hit => ?_,h.todo,h.asked,pile,?_⟩
  · dsimp only at hit
    rw [RustM3.write_val] at hit
    rcases List.mem_or_eq_of_mem_set hit with hit | rfl
    · exact h.dependents x hit
    · exact size
  · dsimp only
    rwa [RustM3.write_val]

/-- Fixing a claim moves it to the claims that wait. -/
theorem Backed.establish (h : Backed g b e ts rs) (room : b < Usize.max) (i : Usize) :
    ∃ u us, «structure».gain.Evidence.establish e i = .ok u ∧ Backed g b u ts us ∧
      us.length + loose u.claims.val = rs.length + loose e.claims.val ∧
      ∀ j : Nat, (u.claims.val[j]?).map (·.dependents) = (e.claims.val[j]?).map (·.dependents) := by
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice «structure».gain.Claim)
      e.claims.slice i = .ok (e.claims.val[i.val]?,e.claims.slice.set_opt i) := RustM3.update _ _
  cases read : e.claims.val[i.val]? with
  | none =>
    refine ⟨e,rs,?_,h,rfl,fun _ => rfl⟩
    simp only [«structure».gain.Evidence.establish,lift,bind_ok,alloc.vec.Vec.deref_mut,
      uncurry_apply_pair,edit,read]
    exact congrArg (fun v => Result.ok {e with claims := v}) (RustM3.Slots.untouched e.claims i)
  | some item =>
    cases fixed : item.fixed with
    | true =>
      refine ⟨e,rs,?_,h,rfl,fun _ => rfl⟩
      simp only [«structure».gain.Evidence.establish,lift,bind_ok,alloc.vec.Vec.deref_mut,
        uncurry_apply_pair,edit,read,fixed,↓reduceIte]
      exact congrArg (fun v => Result.ok {e with claims := v}) (kept read)
    | false =>
      have gain := change_total (fun c : «structure».gain.Claim => if c.fixed then 0 else 1) read
        ({item with fixed := true} : «structure».gain.Claim)
      simp only [fixed,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at gain
      change loose (e.claims.val.set i.val {item with fixed := true}) + 1 = loose e.claims.val at gain
      have once := h.once
      obtain ⟨q,put,pile⟩ := h.ready.push i (by omega)
      refine ⟨{e with claims := RustM3.write e.claims i {item with fixed := true}, ready := q},i::rs,
        ?_,h.edited pile ?_ ?_,?_,fun j => ?_⟩
      · simp only [«structure».gain.Evidence.establish,lift,bind_ok,alloc.vec.Vec.deref_mut,
          uncurry_apply_pair,edit,read,fixed,Bool.false_eq_true,↓reduceIte,put]
        rfl
      · exact h.dependents item (List.mem_of_getElem? read)
      · rw [List.length_cons]
        omega
      · dsimp only
        rw [RustM3.write_val,List.length_cons]
        omega
      · dsimp only
        rw [RustM3.write_val]
        by_cases same : i.val = j
        · subst same
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose,read]
          rfl
        · rw [List.getElem?_set_ne same]

/-- The fields of the evidence as a loop returns them. -/
def parts (e : «structure».gain.Evidence) :=
  (e.absent,e.bound,e.rows,e.supplied,e.claims,e.reasons,e.todo,e.ready)

/-- Every question of a reason gets one claim at most, and its claim depends
on the reason once more. -/
theorem Backed.links (reason : Usize) : ∀ (xs : List «structure».gain.Check)
    (it : Iter «structure».gain.Check) (b : Nat) (e : «structure».gain.Evidence)
    (ts : List (Usize × «structure».gain.Check)) (remaining : Usize), Rest it xs →
    (∀ c ∈ xs, Asked g c) → Backed g b e ts rs → b + xs.length < Usize.max →
    ∃ u us r, «structure».gain.Evidence.support_loop it e.absent e.bound e.rows e.supplied e.claims
        e.reasons e.todo e.ready reason remaining =
          .ok (u.absent,u.bound,u.rows,u.supplied,u.claims,u.reasons,u.todo,u.ready,r) ∧
      Backed g (b+xs.length) u us rs ∧ us.length ≤ ts.length + xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro it b e ts remaining rest _ h _
    refine ⟨e,ts,remaining,?_,h,le_rfl⟩
    rw [«structure».gain.Evidence.support_loop.eq_def,exhausted rest,bind_ok]
    rfl
  | cons c xs ih =>
    intro it b e ts remaining rest ok h room
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [List.length_cons] at room
    obtain ⟨i,u,us,run,good,short,low,few⟩ := h.ask (by omega) (ok c List.mem_cons_self)
    have on := fun e1 (h1 : Backed g (b+1) e1 us rs) remaining1 =>
      ih next (b+1) e1 us remaining1 later (fun x hit => ok x (List.mem_cons_of_mem _ hit)) h1 (by omega)
    have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice «structure».gain.Claim)
        u.claims.slice i = .ok (u.claims.val[i.val]?,u.claims.slice.set_opt i) := RustM3.update _ _
    have read := List.getElem?_eq_getElem low
    generalize u.claims.val[i.val] = item at read
    have same : («structure».gain.Evidence.mk e.absent e.bound e.rows e.supplied e.claims e.reasons
      e.todo e.ready) = e := rfl
    rw [«structure».gain.Evidence.support_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,same,run,bind_ok,lift,alloc.vec.Vec.deref_mut,edit,read]
    have sizes : ∀ n : Nat, n ≤ us.length + xs.length → n ≤ ts.length + (c::xs).length := by
      intro n le
      rw [List.length_cons]
      omega
    have total_ : b + 1 + xs.length = b + (c::xs).length := by rw [List.length_cons]; omega
    split
    · obtain ⟨y,ys,r,finish,good1,few1⟩ := on u good remaining
      refine ⟨y,ys,r,?_,total_ ▸ good1,sizes _ few1⟩
      have back := kept read
      unfold RustM3.write at back
      rw [back]
      exact finish
    · rename_i open_
      have brief := short item (List.mem_of_getElem? read)
      obtain ⟨v,push,eq⟩ := RustM2.push item.dependents reason (by omega)
      have same_ := change_total (fun c : «structure».gain.Claim => if c.fixed then 0 else 1) read
        ({item with dependents := v} : «structure».gain.Claim)
      have once := good.once
      have edited : Backed g (b+1) {u with claims := RustM3.write u.claims i {item with dependents := v}}
          us rs := by
        refine good.edited good.ready ?_ ?_
        · dsimp only
          rw [eq,List.length_append,List.length_singleton]
          omega
        · change loose (u.claims.val.set i.val {item with dependents := v}) +
            (if item.fixed then 0 else 1) = loose u.claims.val + (if item.fixed then 0 else 1) at same_
          omega
      obtain ⟨y,ys,r,finish,good1,few1⟩ := on _ edited (core.num.Usize.saturating_add remaining 1#usize)
      refine ⟨y,ys,r,?_,total_ ▸ good1,sizes _ few1⟩
      rw [push,bind_ok]
      exact finish

end RustM4.Configured.SourceGaining
