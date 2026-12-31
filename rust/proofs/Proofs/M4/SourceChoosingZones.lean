import Proofs.M4.SourceChoosingLinks

/-! The regions of a unit. A part joins at most one region, and it enters the
lists of its region once. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {n S T : Nat} {r : Regions} {i : Usize}

theorem include_loop_runs : ∀ (xs : List Usize) (r : Regions) (j : Usize) (p : Part), Linked n r.parts S T →
    r.parts.val[i.val]? = some p → p.below.val.drop j.val = xs →
      signature.regions.Regions.include_loop r i j ⦃ z => Linked n z.parts S T ∧ z.entries = r.entries ∧
        z.failed = r.failed ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro r j p l read rest
    have here : signature.regions.Regions.at r i = .ok p := by
      simp [signature.regions.Regions.at,fetch,deref_val,read]
    rw [signature.regions.Regions.include_loop.eq_def,here,bind_ok]
    have none : p.below.val[j.val]? = none := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    simp only [deref_val,fetch,none,bind_ok]
    exact returns rfl ⟨l,rfl,rfl⟩
  | cons x xs ih =>
    intro r j p l read rest
    have here : signature.regions.Regions.at r i = .ok p := by
      simp [signature.regions.Regions.at,fetch,deref_val,read]
    rw [signature.regions.Regions.include_loop.eq_def,here,bind_ok]
    have at_j : p.below.val[j.val]? = some x := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    have less := (List.getElem?_eq_some_iff.mp at_j).1
    have next := follows j less p.below.property
    have inside := l.below p (List.mem_of_getElem? read) x (List.mem_of_getElem? at_j)
    simp only [deref_val,fetch,at_j,bind_ok]
    step with alter_runs l inside as ⟨p1,back,read1,writes⟩
    simp only [lift,bind_ok,writes]
    have after := l.mark read1 {p1 with included := true} rfl rfl
    obtain ⟨p2,read2,same⟩ : ∃ p2, (RustM3.write r.parts x {p1 with included := true}).val[i.val]? = some p2 ∧
        p2.below = p.below := by
      rw [RustM3.write_val,List.getElem?_set]
      split
      · rename_i eq
        rw [eq,read] at read1
        cases read1
        have low := (List.getElem?_eq_some_iff.mp read).1
        rw [ite_eq_left (by omega)]
        exact ⟨_,rfl,rfl⟩
      · exact ⟨p,read,rfl⟩
    refine WP.spec_mono (ih {r with parts := RustM3.write r.parts x {p1 with included := true}}
      (core.num.Usize.saturating_add j 1#usize) p2 after read2 ?_) ?_
    · rw [same,next,←List.tail_drop,rest]; rfl
    · rintro z ⟨l1,entries,failed⟩
      exact ⟨l1,entries,failed⟩

theorem include_runs (l : Linked n r.parts S T) (low : i.val < n) :
    signature.regions.Regions.include r i ⦃ z => Linked n z.parts S T ∧ z.entries = r.entries ∧
      z.failed = r.failed ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, r.parts.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem (l.size ▸ low)⟩
  exact include_loop_runs _ r 0#usize x l read rfl

theorem cones_loop_runs : ∀ (k : Nat) (r : Regions) (i : Usize), i.val = k → k ≤ n → Linked n r.parts S T →
    signature.regions.Regions.cones_loop r i ⦃ z => Linked n z.parts S T ∧ z.entries = r.entries ∧
      z.failed = r.failed ⦄ := by
  intro k
  induction k with
  | zero =>
    intro r i zero _ l
    have : i = 0#usize := RustM2.eqval.mpr zero
    subst this
    rw [signature.regions.Regions.cones_loop.eq_def]
    exact returns (by simp) ⟨l,rfl,rfl⟩
  | succ k ih =>
    intro r i eq most l
    have nz : (i != 0#usize) = true := bne_iff_ne.mpr (fun zero => by rw [zero] at eq; simp at eq)
    have less : (core.num.Usize.saturating_sub i 1#usize).val = k := by
      rw [RustM3.sub_val,eq]; rfl
    rw [signature.regions.Regions.cones_loop.eq_def,ite_eq_left nz]
    simp only [lift,bind_ok]
    step with part_runs l (i := core.num.Usize.saturating_sub i 1#usize) (by omega) as ⟨p,read⟩
    split
    · step with include_runs l (i := core.num.Usize.saturating_sub i 1#usize) (by omega) as ⟨r1,l1,entries,failed⟩
      refine WP.spec_mono (ih r1 _ less (by omega) l1) ?_
      rintro z ⟨l2,e,f⟩
      exact ⟨l2,e.trans entries,f.trans failed⟩
    · exact ih r _ less (by omega) l

theorem cones_runs (l : Linked n r.parts S T) :
    signature.regions.Regions.cones r ⦃ z => Linked n z.parts S T ∧ z.entries = r.entries ∧
      z.failed = r.failed ⦄ :=
  cones_loop_runs _ r _ rfl (by simp [l.size]) l

/-- The links that a part still has to give, plus `c`. -/
def loose (c : Nat) (p : Part) : Nat :=
  if p.region = none then p.below.val.length + p.above.val.length + c else 0

theorem enqueue_loop_runs : ∀ (ys : List Usize) (it : Iter Usize) (s : walk.Pending Usize) (xs : List Usize),
    Rest it ys → Stack s xs → xs.length + ys.length ≤ Usize.max →
      signature.regions.Regions.enqueue_loop it s ⦃ t => Stack t (ys.reverse ++ xs) ⦄ := by
  intro ys
  induction ys with
  | nil =>
    intro it s xs rest stack _
    rw [signature.regions.Regions.enqueue_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl stack
  | cons y ys ih =>
    intro it s xs rest stack room
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room
    rw [signature.regions.Regions.enqueue_loop.eq_def,next,bind_ok]
    obtain ⟨t,push,stack'⟩ := stack.push y (by omega)
    change (do
      let stack1 ← walk.Pending.push s y
      signature.regions.Regions.enqueue_loop it' stack1) ⦃ _ ⦄
    rw [push,bind_ok]
    refine WP.spec_mono (ih it' t (y::xs) rest' stack' (by simp only [List.length_cons]; omega)) ?_
    intro z h
    simpa using h

theorem neighbors_runs (l : Linked n r.parts S T) {p : Part} (read : r.parts.val[i.val]? = some p)
    {s : walk.Pending Usize} {xs : List Usize} (stack : Stack s xs)
    (room : xs.length + p.below.val.length + p.above.val.length ≤ Usize.max) :
    signature.regions.Regions.neighbors r i s ⦃ t => ∃ ys, Stack t ys ∧
      ys.length = xs.length + p.below.val.length + p.above.val.length ∧ ∀ y ∈ ys, y ∈ xs ∨ y.val < n ⦄ := by
  have here : signature.regions.Regions.at r i = .ok p := by
    simp [signature.regions.Regions.at,fetch,deref_val,read]
  have mem := List.mem_of_getElem? read
  have enter : ∀ (v : alloc.vec.Vec Usize) (s : walk.Pending Usize),
      signature.regions.Regions.enqueue (alloc.vec.Vec.deref v) s =
        signature.regions.Regions.enqueue_loop ⟨alloc.vec.Vec.deref v,0⟩ s := by
    intro v s
    simp only [signature.regions.Regions.enqueue,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  unfold signature.regions.Regions.neighbors
  rw [here,bind_ok]
  simp only [enter]
  step with enqueue_loop_runs p.below.val ⟨alloc.vec.Vec.deref p.below,0⟩ s xs
    (by simpa using rest_start (alloc.vec.Vec.deref p.below)) stack (by omega) as ⟨t,stack'⟩
  refine WP.spec_mono (enqueue_loop_runs p.above.val ⟨alloc.vec.Vec.deref p.above,0⟩ t _
    (by simpa using rest_start (alloc.vec.Vec.deref p.above)) stack' (by simp; omega)) ?_
  intro z h
  refine ⟨_,h,by simp; omega,?_⟩
  intro y hy
  simp only [List.mem_append,List.mem_reverse] at hy
  rcases hy with above | below | old
  · exact .inr (l.above p mem y above)
  · exact .inr (l.below p mem y below)
  · exact .inl old

/-- The walk of a region ends: a part gives its links once. -/
theorem connect_loop_runs (k : Usize) (room : S + T + 1 ≤ Usize.max) : ∀ (M : Nat) (s : walk.Pending Usize)
    (r : Regions) (xs : List Usize), Stack s xs → (∀ x ∈ xs, x.val < n) → Linked n r.parts S T →
      xs.length + (r.parts.val.map (loose 0)).sum ≤ S + T + 1 → xs.length + (r.parts.val.map (loose 1)).sum ≤ M →
      signature.regions.Regions.connect_loop s r k ⦃ z => Linked n z.parts S T ∧ z.entries = r.entries ∧
        z.failed = r.failed ⦄ := by
  intro M
  induction M with
  | zero =>
    intro s r xs stack _ l _ few
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [signature.regions.Regions.connect_loop.eq_def,stack.nil,bind_ok]
    exact returns rfl ⟨l,rfl,rfl⟩
  | succ M ih =>
    intro s r xs stack low l wide few
    cases xs with
    | nil =>
      rw [signature.regions.Regions.connect_loop.eq_def,stack.nil,bind_ok]
      exact returns rfl ⟨l,rfl,rfl⟩
    | cons x xs =>
      obtain ⟨t,pop,rest⟩ := stack.pop
      simp only [List.length_cons] at wide few
      have low' : ∀ y ∈ xs, y.val < n := fun y hy => low y (by simp [hy])
      rw [signature.regions.Regions.connect_loop.eq_def,pop,bind_ok]
      dsimp only
      step with part_runs l (low x (by simp)) as ⟨p,read⟩
      have onward := ih t r xs rest low' l (by omega) (by omega)
      cases region : p.region with
      | some y => split <;> exact onward
      | none =>
        split
        · change (do
            let (p1,edit_back) ← signature.regions.Regions.edit r x
            let stack2 ← signature.regions.Regions.neighbors (edit_back {p1 with region := some k}) x t
            signature.regions.Regions.connect_loop stack2 (edit_back {p1 with region := some k}) k) ⦃ _ ⦄
          step with alter_runs l (low x (by simp)) as ⟨p1,back,read1,writes⟩
          rw [read] at read1
          cases read1
          rw [writes]
          have l1 := l.mark read {p with region := some k} rfl rfl
          have here := (List.getElem?_eq_some_iff.mp read).1
          have read2 : (RustM3.write r.parts x {p with region := some k}).val[x.val]? =
              some {p with region := some k} := by
            rw [RustM3.write_val,List.getElem?_set_self here]
          have zero := replaced (loose 0) r.parts.val x.val read (d := {p with region := some k})
          have one := replaced (loose 1) r.parts.val x.val read (d := {p with region := some k})
          have before (c : Nat) : loose c p = p.below.val.length + p.above.val.length + c := by simp [loose,region]
          have after (c : Nat) : loose c {p with region := some k} = 0 := by simp [loose]
          rw [before,after] at zero one
          step with neighbors_runs (r := {r with parts := RustM3.write r.parts x {p with region := some k}}) l1 read2
            rest (by dsimp only; omega) as ⟨t2,ys,stack2,size,sources⟩
          refine WP.spec_mono (ih t2 {r with parts := RustM3.write r.parts x {p with region := some k}} ys stack2
            ?_ l1 ?_ ?_) ?_
          · intro y hy
            rcases sources y hy with old | new
            · exact low' y old
            · exact new
          · simp only [RustM3.write_val]; omega
          · simp only [RustM3.write_val]; omega
          · rintro z ⟨l2,e,f⟩
            exact ⟨l2,e,f⟩
        · exact onward

theorem loose_le (l : Linked n r.parts S T) (c : Nat) : (r.parts.val.map (loose c)).sum ≤ S + T + c * n := by
  have : ∀ xs : List Part, (xs.map (loose c)).sum ≤ (xs.map fun p => p.below.val.length).sum +
      (xs.map fun p => p.above.val.length).sum + c * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have one : loose c x ≤ x.below.val.length + x.above.val.length + c := by unfold loose; split <;> omega
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have all := this r.parts.val
  rw [l.size] at all
  have := l.lower
  have := l.upper
  omega

/-- A region that nothing has entered. -/
def Bare (z : Region) : Prop :=
  z.keys.val = [] ∧ z.cone.val = [] ∧ z.open.val = [] ∧ z.report.val = [] ∧ z.rejected.val = []

theorem connect_runs (l : Linked n r.parts S T) (room : S + T + 1 ≤ Usize.max) (low : i.val < n)
    (space : r.entries.val.length < Usize.max) (bare : ∀ z ∈ r.entries.val, Bare z) :
    signature.regions.Regions.connect r i ⦃ z => Linked n z.parts S T ∧
      z.entries.val.length = r.entries.val.length + 1 ∧ ∀ z' ∈ z.entries.val, Bare z' ⦄ := by
  unfold signature.regions.Regions.connect
  obtain ⟨v,push,grown⟩ := RustM2.push r.entries
    (⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,
      false,true,true⟩ : Region) space
  obtain ⟨s,blank,empty⟩ := Stack.fresh Usize
  obtain ⟨t,first,one⟩ := empty.push i (by have := RustM3.spaceForSource; simp; omega)
  simp only [push,blank,first,bind_ok]
  have zero := loose_le l 0
  refine WP.spec_mono (connect_loop_runs (n := n) (S := S) (T := T) (alloc.vec.Vec.len r.entries) room _ t
    {r with entries := v} [i] one (by simpa using low) l (by dsimp only [List.length_cons,List.length_nil]; omega)
    le_rfl) ?_
  rintro z ⟨l1,entries,_⟩
  rw [entries]
  refine ⟨l1,by simp [grown],?_⟩
  intro z' hz
  simp only [grown,List.mem_append,List.mem_singleton] at hz
  rcases hz with old | rfl
  · exact bare z' old
  · exact ⟨by simp,by simp,by simp,by simp,by simp⟩

theorem assemble_loop_runs (room : S + T + 1 ≤ Usize.max) : ∀ (m : Nat) (r : Regions) (i : Usize), n - i.val ≤ m →
    Linked n r.parts S T → r.entries.val.length ≤ i.val → i.val ≤ n → (∀ z ∈ r.entries.val, Bare z) →
      signature.regions.Regions.assemble_loop r i ⦃ v e _b => Linked n v S T ∧ e.val.length ≤ n ∧
        ∀ z ∈ e.val, Bare z ⦄ := by
  intro m
  induction m with
  | zero =>
    intro r i few l count most bare
    rw [signature.regions.Regions.assemble_loop.eq_def]
    have over : ¬ i < alloc.vec.Vec.len r.parts := by
      have := l.size
      rw [UScalar.lt_equiv]
      simp; omega
    rw [ite_eq_right over]
    exact returns rfl ⟨l,by omega,bare⟩
  | succ m ih =>
    intro r i few l count most bare
    rw [signature.regions.Regions.assemble_loop.eq_def]
    have size := l.size
    dsimp only
    split
    · rename_i less
      have low : i.val < n := by
        rw [UScalar.lt_equiv] at less
        simpa [size] using less
      have limit := r.parts.property
      have next := follows i (by omega : i.val < r.parts.val.length) limit
      step with part_runs l low as ⟨p,read⟩
      refine via (fun r1 : Regions => Linked n r1.parts S T ∧ r1.entries.val.length ≤ i.val + 1 ∧
        ∀ z ∈ r1.entries.val, Bare z) ?_ ?_
      · have idle : Result.ok r ⦃ r1 => Linked n r1.parts S T ∧ r1.entries.val.length ≤ i.val + 1 ∧
            ∀ z ∈ r1.entries.val, Bare z ⦄ := returns rfl ⟨l,by omega,bare⟩
        have busy : signature.regions.Regions.connect r i ⦃ r1 => Linked n r1.parts S T ∧
            r1.entries.val.length ≤ i.val + 1 ∧ ∀ z ∈ r1.entries.val, Bare z ⦄ := by
          refine WP.spec_mono (connect_runs l room low (by omega) bare) ?_
          rintro z ⟨l1,size1,bare1⟩
          exact ⟨l1,by omega,bare1⟩
        cases p.region with
        | some y => exact idle
        | none =>
          change (do
            let b1 ← match p.outcome with
              | .Selected _ => Result.ok true
              | .Refused _ _ => Result.ok false
              | .Blocked _ => Result.ok false
            if b1 = true then Result.ok r else signature.regions.Regions.connect r i) ⦃ _ ⦄
          cases p.outcome with
          | Selected b => simpa only [bind_ok,ite_true] using idle
          | Refused a b => simpa only [bind_ok,Bool.false_eq_true,ite_false] using busy
          | Blocked b => simpa only [bind_ok,Bool.false_eq_true,ite_false] using busy
      · rintro r1 ⟨l1,few1,bare1⟩
        simp only [lift,bind_ok]
        exact ih r1 _ (by omega) l1 (by omega) (by omega) bare1
    · exact returns rfl ⟨l,by omega,bare⟩

theorem assembled_runs (l : Linked n r.parts S T) (room : S + T + 1 ≤ Usize.max) (blank : r.entries.val = []) :
    signature.regions.Regions.assemble r ⦃ z => Linked n z.parts S T ∧ z.entries.val.length ≤ n ∧
      ∀ e ∈ z.entries.val, Bare e ⦄ := by
  unfold signature.regions.Regions.assemble
  step with assemble_loop_runs room n r 0#usize (by omega) l (by simp [blank]) (by simp) (by simp [blank])
    as ⟨v,e,b,l1,few,bare⟩
  exact ⟨l1,few,bare⟩

/-- Numbers below `i` in increasing order. -/
def Climbing (i : Nat) (xs : List Nat) : Prop := xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x < i

theorem Climbing.mono {a b : Nat} {xs : List Nat} (h : Climbing a xs) (le : a ≤ b) : Climbing b xs :=
  ⟨h.1,fun x hx => (h.2 x hx).trans_le le⟩

theorem Climbing.more {a : Nat} {xs : List Nat} (h : Climbing a xs) : Climbing (a+1) (xs ++ [a]) := by
  refine ⟨List.pairwise_append.mpr ⟨h.1,by simp,?_⟩,?_⟩
  · intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact h.2 x hx
  · intro x hx
    rcases List.mem_append.mp hx with old | new
    · exact (h.2 x old).trans (Nat.lt_succ_self a)
    · rw [List.mem_singleton.mp new]
      exact Nat.lt_succ_self a

theorem Climbing.few {a : Nat} {xs : List Nat} (h : Climbing a xs) : xs.length ≤ a := by
  have once : xs.Nodup := h.1.imp fun less => Nat.ne_of_lt less
  have := (List.subperm_of_subset once (fun x hx => List.mem_range.mpr (h.2 x hx))).length_le
  simpa using this

/-- The lists of a region after its parts below `a` and the keys `ks`. -/
structure Zone (a : Nat) (ks : List Key) (z : Region) : Prop where
  cone : Climbing a (z.cone.val.map UScalar.val)
  opened : Climbing a (z.open.val.map UScalar.val)
  rejected : Climbing a (z.rejected.val.map fun x => x.1.val)
  keys : z.keys.val.Sublist ks
  report : z.report.val.Sublist ks

theorem Bare.zone {z : Region} (h : Bare z) : Zone 0 [] z := by
  obtain ⟨keys,cone,opened,report,rejected⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [cone]; exact ⟨by simp,by simp⟩
  · rw [opened]; exact ⟨by simp,by simp⟩
  · rw [rejected]; exact ⟨by simp,by simp⟩
  · rw [keys]
  · rw [report]

theorem Zone.mono {a b : Nat} {ks : List Key} {z : Region} (h : Zone a ks z) (le : a ≤ b) : Zone b ks z :=
  ⟨h.cone.mono le,h.opened.mono le,h.rejected.mono le,h.keys,h.report⟩

/-- An edited table keeps a property of its entries. -/
theorem written_all {α : Type} {P : α → Prop} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (all : ∀ z ∈ v.val, P z) (new : P x) : ∀ z ∈ (RustM3.write v i x).val, P z := by
  intro z hz
  rcases List.mem_or_eq_of_mem_set (by simpa [RustM3.write_val] using hz) with old | rfl
  · exact all z old
  · exact new

theorem edited_size {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α) :
    (⟨v.slice.set_opt i (some x)⟩ : alloc.vec.Vec α).val.length = v.val.length := by
  change (RustM3.write v i x).val.length = v.val.length
  simp [RustM3.write_val]

theorem distribute_loop_runs : ∀ (m : Nat) (r : Regions) (i : Usize), n - i.val ≤ m →
    Linked n r.parts S T → i.val ≤ n → (∀ z ∈ r.entries.val, Zone i.val [] z) →
      signature.regions.Regions.distribute_loop r i ⦃ v e _b => Linked n v S T ∧
        e.val.length = r.entries.val.length ∧ ∀ z ∈ e.val, Zone n [] z ⦄ := by
  intro m
  induction m with
  | zero =>
    intro r i few l most all
    rw [signature.regions.Regions.distribute_loop.eq_def]
    have over : ¬ i < alloc.vec.Vec.len r.parts := by
      have := l.size
      rw [UScalar.lt_equiv]
      simp; omega
    rw [ite_eq_right over]
    exact returns rfl ⟨l,rfl,fun z hz => (all z hz).mono most⟩
  | succ m ih =>
    intro r i few l most all
    rw [signature.regions.Regions.distribute_loop.eq_def]
    have size := l.size
    dsimp only
    split
    · rename_i less
      have low : i.val < n := by
        rw [UScalar.lt_equiv] at less
        simpa [size] using less
      have limit := r.parts.property
      have next := follows i (by omega : i.val < r.parts.val.length) limit
      step with part_runs l low as ⟨p,read⟩
      have grow : ∀ z ∈ r.entries.val, Zone (i.val+1) [] z := fun z hz => (all z hz).mono (Nat.le_succ _)
      refine via (fun e : alloc.vec.Vec Region => e.val.length = r.entries.val.length ∧
        ∀ z ∈ e.val, Zone (i.val+1) [] z) ?_ ?_
      · cases p.region with
        | none => exact returns rfl ⟨rfl,grow⟩
        | some id =>
          simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
          cases slot : r.entries.val[id.val]? with
          | none =>
            simp only [RustM3.Slots.untouched]
            exact returns rfl ⟨rfl,grow⟩
          | some z =>
            have old := all z (List.mem_of_getElem? slot)
            have cone := old.cone.few
            have opened := old.opened.few
            have rejected := old.rejected.few
            simp only [List.length_map] at cone opened rejected
            obtain ⟨w1,push1,grown1⟩ := RustM2.push z.cone i (by omega)
            obtain ⟨w2,push2,grown2⟩ := RustM2.push z.open i (by omega)
            have cone' : Climbing (i.val+1) (w1.val.map UScalar.val) := by
              rw [grown1,List.map_append]; exact old.cone.more
            have opened' : Climbing (i.val+1) (w2.val.map UScalar.val) := by
              rw [grown2,List.map_append]; exact old.opened.more
            have later : ∀ x : Region, Zone (i.val+1) [] x → ∀ z ∈ (RustM3.write r.entries id x).val,
                Zone (i.val+1) [] z := fun x new =>
              written_all (P := Zone (i.val+1) []) (fun z hz => (all z hz).mono (Nat.le_succ _)) new
            simp only [push1,bind_ok]
            cases p.outcome with
            | Selected b =>
              cases b
              · simp only [Bool.false_eq_true,ite_false]
                exact returns rfl ⟨edited_size _ _ _,later _ ⟨cone',old.opened.mono (Nat.le_succ _),
                  old.rejected.mono (Nat.le_succ _),old.keys,old.report⟩⟩
              · simp only [ite_true]
                exact returns rfl ⟨edited_size _ _ _,later _ ⟨cone',old.opened.mono (Nat.le_succ _),
                  old.rejected.mono (Nat.le_succ _),old.keys,old.report⟩⟩
            | Refused a b =>
              obtain ⟨w3,push3,grown3⟩ := RustM2.push z.rejected (i,a) (by omega)
              have rejected' : Climbing (i.val+1) (w3.val.map fun x => x.1.val) := by
                rw [grown3,List.map_append]; exact old.rejected.more
              cases z.grounded_product <;>
                simp only [push2,push3,Bool.false_eq_true,ite_false,ite_true,bind_ok] <;>
                exact returns rfl ⟨edited_size _ _ _,later _ ⟨cone',opened',rejected',old.keys,old.report⟩⟩
            | Blocked b =>
              cases z.passive_readers <;>
                simp only [push2,Bool.false_eq_true,ite_false,ite_true,bind_ok] <;>
                exact returns rfl ⟨edited_size _ _ _,later _ ⟨cone',opened',
                  old.rejected.mono (Nat.le_succ _),old.keys,old.report⟩⟩
      · rintro e ⟨same,all'⟩
        simp only [lift,bind_ok]
        refine WP.spec_mono (ih {r with entries := e} (core.num.Usize.saturating_add i 1#usize) (by omega) l
          (by omega) (by rw [next]; exact all')) ?_
        rintro ⟨v,e',b⟩ ⟨l',size',all2⟩
        exact ⟨l',size'.trans same,all2⟩
    · rename_i less
      rw [UScalar.lt_equiv] at less
      have : i.val = n := by
        have : ¬ i.val < r.parts.val.length := by simpa using less
        omega
      rw [← this]
      exact returns rfl ⟨this ▸ l,rfl,all⟩

theorem distribute_runs (l : Linked n r.parts S T) (bare : ∀ z ∈ r.entries.val, Bare z) :
    signature.regions.Regions.distribute r ⦃ z => Linked n z.parts S T ∧
      z.entries.val.length = r.entries.val.length ∧ ∀ e ∈ z.entries.val, Zone n [] e ⦄ := by
  unfold signature.regions.Regions.distribute
  step with distribute_loop_runs n r 0#usize (by omega) l (by simp) (fun z hz => (bare z hz).zone)
    as ⟨v,e,b,l1,same,all⟩
  exact ⟨l1,same,all⟩

theorem place_runs {ks : List Key} {g : Partition} (h : Parted ks g) (l : Linked g.groups.val.length r.parts S T)
    {xs : List Key} (room : xs.length < Usize.max) (all : ∀ z ∈ r.entries.val, Zone n xs z) (k : Key) :
    signature.regions.Regions.place r g k ⦃ z => z.parts = r.parts ∧
      z.entries.val.length = r.entries.val.length ∧ ∀ e ∈ z.entries.val, Zone n (xs ++ [k]) e ⦄ := by
  have grow : ∀ z ∈ r.entries.val, Zone n (xs ++ [k]) z := fun z hz =>
    ⟨(all z hz).cone,(all z hz).opened,(all z hz).rejected,
      (all z hz).keys.trans (List.sublist_append_left _ _),(all z hz).report.trans (List.sublist_append_left _ _)⟩
  unfold signature.regions.Regions.place
  step with parent_runs h k as ⟨o,inside⟩
  cases o with
  | none => exact returns rfl ⟨rfl,rfl,grow⟩
  | some i =>
    dsimp only
    step with part_runs l (inside i rfl) as ⟨p,read⟩
    cases p.region with
    | none => exact returns rfl ⟨rfl,rfl,grow⟩
    | some id =>
      have choose : (match p.outcome with
          | .Selected _ => Result.ok false
          | .Refused _ _ => Result.ok true
          | .Blocked _ => Result.ok false) ⦃ _b => True ⦄ := by
        split <;> exact returns rfl trivial
      dsimp only
      step with choose as ⟨own⟩
      simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
      cases slot : r.entries.val[id.val]? with
      | none =>
        simp only [RustM3.Slots.untouched]
        exact returns rfl ⟨rfl,rfl,grow⟩
      | some z =>
        have old := all z (List.mem_of_getElem? slot)
        have keys := old.keys.length_le
        have report := old.report.length_le
        obtain ⟨w1,push1,grown1⟩ := RustM2.push z.keys k (by omega)
        obtain ⟨w2,push2,grown2⟩ := RustM2.push z.report k (by omega)
        have keys' : w1.val.Sublist (xs ++ [k]) := by rw [grown1]; exact old.keys.append (List.Sublist.refl _)
        have report' : w2.val.Sublist (xs ++ [k]) := by rw [grown2]; exact old.report.append (List.Sublist.refl _)
        simp only [push1,bind_ok]
        split
        · simp only [push2,bind_ok]
          exact returns rfl ⟨rfl,edited_size _ _ _,written_all (P := Zone n (xs ++ [k])) grow
            ⟨old.cone,old.opened,old.rejected,keys',report'⟩⟩
        · exact returns rfl ⟨rfl,edited_size _ _ _,written_all (P := Zone n (xs ++ [k])) grow
            ⟨old.cone,old.opened,old.rejected,keys',old.report.trans (List.sublist_append_left _ _)⟩⟩

theorem gather_loop_runs {ks : List Key} {g : Partition} (h : Parted ks g) : ∀ (ys : List Key) (it : Iter Key)
    (r : Regions) (xs : List Key), Rest it ys → Linked g.groups.val.length r.parts S T →
      xs.length + ys.length ≤ Usize.max → (∀ z ∈ r.entries.val, Zone n xs z) →
      signature.regions.Regions.collect_loop it r g ⦃ z => z.parts = r.parts ∧
        z.entries.val.length = r.entries.val.length ∧ ∀ e ∈ z.entries.val, Zone n (xs ++ ys) e ⦄ := by
  intro ys
  induction ys with
  | nil =>
    intro it r xs rest l room all
    rw [signature.regions.Regions.collect_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨rfl,rfl,by simpa using all⟩
  | cons y ys ih =>
    intro it r xs rest l room all
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room
    rw [signature.regions.Regions.collect_loop.eq_def,next,bind_ok]
    step with place_runs h l (by omega) all y as ⟨r1,parts,same,all1⟩
    refine WP.spec_mono (ih it' r1 (xs ++ [y]) rest' (by rw [parts]; exact l) (by simp; omega) all1) ?_
    rintro z ⟨parts',same',all'⟩
    exact ⟨parts'.trans parts,same'.trans same,by simpa using all'⟩

/-- The regions of a unit. Their part lists increase, and their keys are keys of the unit. -/
theorem gather_runs {ks : List Key} {g : Partition} (h : Parted ks g)
    (l : Linked g.groups.val.length r.parts S T) (room : S + T + 1 ≤ Usize.max) (blank : r.entries.val = [])
    (xs : Slice Key) : signature.regions.Regions.collect r g xs ⦃ z =>
      z.entries.val.length ≤ g.groups.val.length ∧ ∀ e ∈ z.entries.val, Zone g.groups.val.length xs.val e ⦄ := by
  unfold signature.regions.Regions.collect
  split
  · step with cones_runs l as ⟨r1,l1,same1,_⟩
    step with assembled_runs l1 room (by rw [same1]; exact blank) as ⟨r2,l2,few,bare⟩
    step with distribute_runs l2 bare as ⟨r3,l3,same3,all⟩
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    refine WP.spec_mono (gather_loop_runs h xs.val ⟨xs,0⟩ r3 [] (by simpa using rest_start xs) l3
      (by simp) all) ?_
    rintro z ⟨_,same,all'⟩
    exact ⟨by omega,by simpa using all'⟩
  · exact returns rfl ⟨by simp [blank],by simp [blank]⟩

end RustM4.Configured.SourceChoosing
