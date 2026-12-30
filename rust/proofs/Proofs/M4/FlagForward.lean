import Proofs.M4.FlagQueue

/-! The first insertion at a reader key pays for the actual
forwarding loop. Both an absent reader and a repeated key leave
the stack unchanged. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

variable {g : graph.Graph} {c : Clause} {xs : List Mark} {used due : Nat}

theorem forward_list {it : Iter graph.Node} {p : walk.Pending Mark} {ns}
    (tail : Rest it ns) (stack : Stack p xs) (valid : ∀ x ∈ xs, Addressed g x)
    (room : xs.length + ns.length ≤ Usize.max) :
    ∃ t ys, Clause.forward_loop it p = .ok t ∧ Stack t ys ∧
      (∀ y ∈ ys, Addressed g y) ∧ ys.length = xs.length + ns.length := by
  induction ns generalizing p it xs with
  | nil =>
    rw [Clause.forward_loop,exhausted tail,bind_ok]
    exact ⟨p,xs,rfl,stack,valid,rfl⟩
  | cons n rest ih =>
    obtain ⟨j,get,more⟩ := RustM2.more tail
    rw [List.length_cons] at room
    obtain ⟨q,put,next⟩ := stack.push (.Expression n) (by omega)
    have ok : ∀ y ∈ Mark.Expression n :: xs, Addressed g y := by
      intro y mem
      rcases List.mem_cons.mp mem with rfl | hit
      · exact trivial
      exact valid y hit
    obtain ⟨t,ys,run,left,inside,count⟩ := ih more next ok (by simp; omega)
    rw [Clause.forward_loop,get,bind_ok]
    refine ⟨t,ys,by simp [put,run],left,inside,?_⟩
    rw [List.length_cons] at count ⊢
    omega

theorem Queue.forward (q : Queue g c xs used due)
    (room : due ≤ Usize.max) (space : used < Usize.max)
    (s : scope.Scopes) (a b : Usize) :
    ∃ t v ys, Clause.forward c s a b = .ok (t,{s with unused := v}) ∧
      Queue g t ys (used+1) due := by
  obtain ⟨fresh,u,store,aligned,newKey,state⟩ := insert q.reached a b () (q.count.trans_lt space)
  rw [Clause.forward,store,bind_ok]
  cases fresh with
  | false =>
    change u = c.reached at state
    subst u
    exact ⟨c,s.unused,xs,by simp,q.more (Nat.le_succ _) (Nat.le_refl _)⟩
  | true =>
    simp only [↓reduceIte] at state
    obtain ⟨size,entries⟩ := state
    have count : u.entries.val.length ≤ used+1 := by
      rw [size,List.length_append,List.length_singleton]
      exact Nat.succ_le_succ q.count
    have keep (i j) (old : Entry c.reached i j ()) : Entry u i j () :=
      (entries i j ()).mpr (.inl old)
    obtain ⟨ids,spare,bill⟩ := q.bill
    obtain ⟨answer,get,found⟩ := indexed q.readers.valid a b
    cases answer with
    | none =>
      exact ⟨{c with reached := u},s.unused,xs,by simp [get],q.readers,q.sources,aligned,
        count,q.stack,q.valid,ids,spare.extend keep,bill⟩
    | some k =>
      have key := (found k).mp rfl
      obtain ⟨ns,read⟩ := Configured.Absent.element (q.readers.inside a b k key)
      have fresh : ¬Entry c.reached a b () := fun old => (newKey.mp rfl) ⟨(),old⟩
      have now : Entry u a b () := (entries a b ()).mpr (.inr ⟨rfl,rfl,trivial⟩)
      obtain ⟨rest,left,cost⟩ := spare.spend q.readers key fresh keep now read
      obtain ⟨v,usedBit⟩ := mark_used s a
      obtain ⟨p,ys,run,stack,ok,len⟩ :=
        forward_list (rest_start (alloc.vec.Vec.deref ns)) q.stack q.valid
          (by rw [deref_val]; omega)
      rw [deref_val] at len
      refine ⟨{c with work := p,reached := u},v,ys,?_,q.readers,q.sources,aligned,count,
        stack,ok,rest,left,show ys.length + total (price c) rest ≤ _ by omega⟩
      simp [get,fetch,read,usedBit,core.slice.Slice.iter,run]

end RustM4.FixedMiss
