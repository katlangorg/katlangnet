import Proofs.M4.Revisit

namespace RustM4.Structural

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {w : preflight.Walk} {p : Part} {path : preflight.Path}
variable {n : Nat} {s : Option graph.Site}

def start (p : Part) (s : Option graph.Site) (w : preflight.Walk)
    (prior weight : Usize) : preflight.Frame :=
  ⟨p,⟨prior,s⟩,weight,0#usize,alloc.vec.Vec.len w.heights,0#usize⟩

private theorem extended {v : preflight.Walk} (ok : Consistent w)
    (size : v.slots.entries.val.length = w.slots.entries.val.length + 1)
    (append : v.heights.val = w.heights.val ++ [none])
    (update : ∀ i j k, Entry v.slots i j k ↔ Entry w.slots i j k ∨
      i = (address p).1 ∧ j = (address p).2 ∧ k = alloc.vec.Vec.len w.heights) :
    Consistent v ∧ Measured v p none ∧ (∀ q h, Measured w q h → Measured v q h) := by
  have len : (alloc.vec.Vec.len w.heights).val = w.heights.val.length := by simp
  refine ⟨⟨by simp [size,append,ok.length],?_,?_⟩,?_,?_⟩
  · intro i j k read
    rw [append,List.length_append,List.length_singleton]
    rcases (update i j k).mp read with old|⟨_,_,rfl⟩
    · exact Nat.lt_succ_of_lt (ok.bounds _ _ _ old)
    omega
  · intro i j u b k one two
    rw [update] at one two
    rcases one with x|⟨rfl,rfl,rfl⟩ <;> rcases two with y|⟨e,f,h⟩
    · exact ok.distinct _ _ _ _ _ x y
    · have := ok.bounds _ _ _ x
      rw [h,len] at this
      omega
    · have := ok.bounds _ _ _ y
      omega
    exact ⟨e.symm,f.symm⟩
  · refine ⟨_,(update _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩),?_⟩
    simp [append]
  rintro q h ⟨i,seen,get⟩
  exact ⟨i,(update _ _ _).mpr (.inl seen),
    by rwa [append,List.getElem?_append_left (ok.bounds _ _ _ seen)]⟩

theorem discovered (index : Aligned w.slots) (ok : Consistent w)
    {xs} (tasks : Stack w.work xs)
    (room : w.heights.val.length < Usize.max) (capacity : xs.length < Usize.max)
    (new : ¬∃ i, At w p i) (part : Charge g w.profile path.nearest p n s)
    (fits : path.prior.val + n ≤ w.limit.val) :
    ∃ t, ∃ prior weight : Usize, preflight.Walk.enter w g p path = .ok t ∧
      prior.val = path.prior.val + n ∧ weight.val = n ∧
      Stack t.work (.More (start p s w prior weight)::xs) ∧
      t.failure = w.failure ∧ t.profile = w.profile ∧ t.limit = w.limit ∧
      Aligned t.slots ∧ t.heights.val = w.heights.val ++ [none] ∧ Consistent t ∧ Measured t p none ∧
        (∀ q h, Measured w q h → Measured t q h) ∧
        ∀ q i, At t q i ↔ At w q i ∨ (q = p ∧ i = alloc.vec.Vec.len w.heights) := by
  obtain ⟨location,m,cost,size⟩ := measure part
  have call := absent index new
  let k := core.num.Usize.saturating_add path.prior m
  have total : k.val = path.prior.val + n := by
    have le : w.limit.val ≤ Usize.max := by
      simp only [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt w.limit.hBounds
    rw [saturated,size,min_eq_right (fits.trans le)]
  have within : ¬k > w.limit := by simp [UScalar.lt_equiv,total,fits]
  obtain ⟨v,push,append⟩ := RustM2.push w.heights none room
  obtain ⟨fresh,u,store,aligned,isNew,updated⟩ := Ownership.insert index
    (address p).1 (address p).2 (alloc.vec.Vec.len w.heights) (by rwa [ok.length])
  have flag := isNew.mpr new
  subst fresh
  obtain ⟨len,indices⟩ := updated
  obtain ⟨work,run,stack⟩ := Stack.push tasks (.More (start p s w k m)) capacity
  let t := { w with heights := v, slots := u, work := work }
  have memo := extended (v := t) (p := p) ok (by simp [t,len]) append indices
  have update : ∀ q i, At t q i ↔ At w q i ∨ (q = p ∧ i = alloc.vec.Vec.len w.heights) := by
    intro q i
    rw [At,show t.slots = u from rfl,indices]
    apply or_congr Iff.rfl
    exact ( ⟨fun ⟨e,f,h⟩ => ⟨injective (Prod.ext e f),h⟩,
      fun ⟨same,h⟩ => ⟨by rw [same],by rw [same],h⟩⟩)
  refine ⟨t,k,m,?_,total,size,stack,rfl,rfl,rfl,aligned,append,memo.1,memo.2.1,memo.2.2,update⟩
  rw [preflight.Walk.enter,key,bind_ok]
  cases eq : address p with
  | mk a b =>
    simp only [eq] at call store
    unfold start k at run
    unfold k at within
    simp [t,location,cost,lift,call,push,store,run]
    intro over
    exact (within over).elim

end RustM4.Structural
