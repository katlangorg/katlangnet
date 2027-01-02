import Proofs.M4.SourceScheduledResolutionLead

/-! The table of votes while its order changes. A vote moves only inside the
order, each step of a turn uses up one mark, and the names that the votes
stand for do not change. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open Access.Root
open katlang_kernel.«structure».inputs (Votes Vote Direction)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d : Nat}
  {v u : Votes} {m a b a' b' : Nat} {key : Usize}

/-- Every vote keeps its place inside the order. -/
structure Placed (v : Votes) : Prop where
  original : ∀ x ∈ v.original.val, x.val < v.values.val.length
  places : ∀ x ∈ v.values.val, x.place.val = 0 ∨ x.place.val < v.order.val.length

theorem Placed.write {x : Vote} (h : Placed v)
    (ok : x.place.val = 0 ∨ x.place.val < v.order.val.length) :
    Placed {v with values := RustM3.write v.values key x} := by
  refine ⟨by simpa [RustM3.write_val] using h.original,?_⟩
  intro y hit
  simp only [RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with old | rfl
  · exact h.places y old
  · exact ok

private theorem weighted {x y : Vote} {l r : Usize} (run : Vote.weight x l r = .ok y) :
    y.place = x.place := by
  unfold Vote.weight at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨p,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some _ =>
    cases p with
    | none => simp at run
    | some _ => cases Result.ok_injective run; rfl

private theorem marks_placed (g : graph.Graph) (s : scope.Scopes) (key : Usize) :
    ∀ n v, Placed v → key.val < v.values.val.length →
      Returns Placed (Votes.record_loop n v g s key) := by
  apply Votes.record_loop.fixpoint_induct g s key
    (motive := fun loop => ∀ n v, Placed v → key.val < v.values.val.length →
      Returns Placed (loop n v))
  · frame_admissible
  intro loop ih n v h low u run
  dsimp only at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some r =>
    cases above : r.parent <;> simp only [above] at run
    · cases Result.ok_injective run; exact h
    obtain ⟨e,_,run⟩ := returned run
    cases term : e.term <;> simp only [term] at run <;>
      try (cases Result.ok_injective run; exact h)
    obtain ⟨⟨w,back⟩,edit,run⟩ := returned run
    obtain ⟨⟨_,_⟩,known,read,rfl⟩ := finishes (vote_edit low)
    cases Result.ok_injective (known.symm.trans edit)
    obtain ⟨x,weight,run⟩ := returned run
    refine ih _ _ (h.write ?_) (by simpa [RustM3.write_val] using low) u run
    rw [weighted weight]
    exact h.places w (List.mem_of_getElem? read)

private theorem id_placed {word : graph.Name} (h : Placed v) (room : v.values.val.length < Usize.max)
    (run : Votes.id v word = .ok (key,u)) : Placed u := by
  unfold Votes.id at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | some k => cases Result.ok_injective run; exact h
  | none =>
    obtain ⟨⟨_,i⟩,_,run⟩ := returned run
    obtain ⟨x,new,run⟩ := returned run
    cases Result.ok_injective new
    obtain ⟨w,push,eq⟩ := RustM2.push v.values
      (⟨word,none,false,0#u64,0#u64,0#usize⟩ : Vote) room
    obtain ⟨w',again,run⟩ := returned run
    cases Result.ok_injective (push.symm.trans again)
    cases Result.ok_injective run
    refine ⟨fun x hit => ?_,fun x hit => ?_⟩
    · simp only [eq,List.length_append,List.length_singleton]
      exact (h.original x hit).trans (Nat.lt_succ_self _)
    · simp only [eq,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact h.places x old
      · exact .inl rfl

/-- A counted read votes once, and its vote gets the next place. -/
theorem counted_vote (q : Ground g s d) (h : Tally g v m a b) (p : Placed v) (room : m < Usize.max)
    {n : graph.Node} (at_ : Written g n) (marks : Marked g s n a' b')
    (one : a + a' ≤ Usize.max) (two : b + b' ≤ Usize.max) (word : graph.Name)
    (guard : Option graph.Node) :
    «structure».inputs.Votes.record v g s ⟨word,n,guard⟩ (some true)
      ⦃ u => Tally g u (m+1) (a+a') (b+b') ∧ Placed u ⦄ := by
  unfold «structure».inputs.Votes.record
  refine via _ (both (id_runs h word room)
    (fun x run => id_placed (key := x.1) (u := x.2) p (h.values.trans_lt room) run))
    (fun ⟨key,u⟩ ok => ?_)
  obtain ⟨⟨tally,low,order,original⟩,p⟩ := ok
  dsimp only at tally low order original p
  refine via (fun r => r = (u,false)) (returns (by simp) rfl) (fun ⟨u',skip⟩ same => ?_)
  cases same
  simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
  split
  · next none => simp at none
  refine via _ (vote_runs low) (fun w old => ?_)
  refine via (fun y => (Tally g y (m+1) a b ∧ Placed y) ∧ key.val < y.values.val.length) ?_
    (fun y ok => both (marks_runs q marks y a b ok.1.1 ok.2 one two)
      (marks_placed g s key n y ok.1.2 ok.2))
  split
  case isFalse => exact returns rfl ⟨⟨tally,p⟩,low⟩
  case isTrue =>
    obtain ⟨o,push,eq⟩ := RustM2.push u.order key (by rw [order]; exact h.order.trans_lt room)
    obtain ⟨r,again,same⟩ := RustM2.push u.original key
      (by rw [original]; exact h.original.trans_lt room)
    have next : Tally g {u with order := o, original := r} (m+1) a b := by
      refine ⟨tally.index,tally.keys,tally.size,tally.values,?_,?_,?_,tally.marks,tally.first⟩
      · have := h.order
        simp only [eq,order,List.length_append,List.length_singleton]
        omega
      · have := h.original
        simp only [same,original,List.length_append,List.length_singleton]
        omega
      · intro x hit
        simp only [eq,List.mem_append,List.mem_singleton] at hit
        rcases hit with old | rfl
        · exact tally.listed x old
        · exact low
    have more : Placed {u with order := o, original := r} := by
      refine ⟨fun x hit => ?_,fun x hit => ?_⟩
      · simp only [same,List.mem_append,List.mem_singleton] at hit
        rcases hit with old | rfl
        · exact p.original x old
        · exact low
      · simp only [eq,List.length_append,List.length_singleton]
        rcases p.places x hit with zero | inside
        · exact .inl zero
        · exact .inr (by omega)
    obtain ⟨⟨x,back⟩,edit,known,rfl⟩ :=
      finishes (vote_edit (v := {u with order := o, original := r}) low)
    have mem := List.mem_of_getElem? known
    simp only [push,again,bind_ok,edit,uncurry_apply_pair]
    refine returns rfl ⟨⟨next.write le_rfl le_rfl (next.marks x mem).1 (next.marks x mem).2 ?_,
      more.write (.inr ?_)⟩,?_⟩
    · intro y hit
      cases hit
      exact at_.low
    · simp [eq]
    · simpa [RustM3.write_val] using low

/-- What one turn keeps. -/
structure Turned (g : graph.Graph) (v : Votes) (m a b : Nat) (u : Votes) : Prop where
  tally : Tally g u m a b
  placed : Placed u
  size : u.values.val.length = v.values.val.length
  original : u.original = v.original

private theorem move_runs (h : Tally g v m a b) (p : Placed v)
    (low : key.val < v.values.val.length) {i : Usize} (inside : i.val < v.order.val.length) :
    Votes.move_to v key i ⦃ u => Turned g v m a b u ∧
      u.order.val.length = v.order.val.length ∧
      ∀ (k : Nat) x, v.values.val[k]? = some x → ∃ y, u.values.val[k]? = some y ∧
        y.left = x.left ∧ y.right = x.right ⦄ := by
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Usize)
      v.order.slice i = .ok (v.order.val[i.val]?,v.order.slice.set_opt i) := RustM3.update _ _
  unfold Votes.move_to
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,write,
    List.getElem?_eq_getElem inside]
  refine via _ (vote_edit (v := {v with order := RustM3.write v.order i key}) low)
    (fun ⟨x,back⟩ ok => ?_)
  obtain ⟨old,rfl⟩ := ok
  have mem := List.mem_of_getElem? old
  refine returns rfl ⟨⟨⟨h.index,?_,h.size,?_,?_,h.original,?_,?_,?_⟩,⟨?_,?_⟩,?_,rfl⟩,?_,?_⟩
  · simpa [RustM3.write_val] using h.keys
  · simpa [RustM3.write_val] using h.values
  · simpa [RustM3.write_val] using h.order
  · intro y hit
    simp only [RustM3.write_val,List.length_set] at hit ⊢
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact h.listed y old
    · exact low
  · intro y hit
    simp only [RustM3.write_val] at hit
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact h.marks y old
    · exact h.marks x mem
  · intro y hit
    simp only [RustM3.write_val] at hit
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact h.first y old
    · exact h.first x mem
  · simpa [RustM3.write_val] using p.original
  · intro y hit
    simp only [RustM3.write_val,List.length_set] at hit ⊢
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact p.places y old
    · exact .inr inside
  · simp [RustM3.write_val]
  · simp [RustM3.write_val]
  · intro k y hit
    simp only [RustM3.write_val,List.getElem?_set]
    split
    · next same =>
      rw [← same] at hit
      cases Option.some.inj (hit.symm.trans old)
      exact ⟨{x with place := i},rfl,rfl,rfl⟩
    · exact ⟨y,hit,rfl,rfl⟩

private def lead (dir : Direction) (x : Vote) : Nat :=
  match dir with
  | .Left => x.left.val - x.right.val
  | .Right => x.right.val - x.left.val

/-- Vote weights are 64-bit counters on both target architectures. -/
private theorem difference (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U64.saturating_sub,UScalar.saturating_sub,UScalar.val,Nat.zero_max,
    BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) x.hBounds)

private theorem remaining_runs (x : Vote) (dir : Direction) :
    Vote.remaining x dir ⦃ n => n.val = lead dir x ⦄ := by
  cases dir <;> exact returns rfl (difference _ _)

private theorem step_runs (x : Vote) (dir : Direction) (more : lead dir x ≠ 0) :
    Vote.step x dir ⦃ y => lead dir y + 1 = lead dir x ∧ y.left.val ≤ x.left.val ∧
      y.right.val ≤ x.right.val ∧ y.place = x.place ∧ y.first = x.first ⦄ := by
  have one : (1#u64 : U64).val = 1 := rfl
  cases dir
  · have less : (core.num.U64.saturating_sub x.left 1#u64).val = x.left.val - 1 := by
      rw [difference,one]
    refine returns (x := {x with left := core.num.U64.saturating_sub x.left 1#u64})
      (by simp only [Vote.step,lift,bind_ok])
      ⟨?_,?_,le_rfl,rfl,rfl⟩ <;> simp only [lead,less] at more ⊢ <;> omega
  · have less : (core.num.U64.saturating_sub x.right 1#u64).val = x.right.val - 1 := by
      rw [difference,one]
    refine returns (x := {x with right := core.num.U64.saturating_sub x.right 1#u64})
      (by simp only [Vote.step,lift,bind_ok])
      ⟨?_,le_rfl,?_,rfl,rfl⟩ <;> simp only [lead,less] at more ⊢ <;> omega

private theorem Turned.trans {w : Votes} (h : Turned g v m a b u) (k : Turned g u m a b w) :
    Turned g v m a b w :=
  ⟨k.tally,k.placed,k.size.trans h.size,k.original.trans h.original⟩

private theorem swap_runs {dir : Direction} {r : Nat}
    (ih : ∀ v : Votes, Tally g v m a b → Placed v → key.val < v.values.val.length →
      (∀ x, v.values.val[key.val]? = some x → lead dir x ≤ r) →
      Votes.turn_loop v key dir ⦃ u => Turned g v m a b u ⦄)
    (h : Tally g v m a b) (p : Placed v) {x : Vote}
    (read : v.values.val[key.val]? = some x) (few : lead dir x ≤ r + 1) (more : lead dir x ≠ 0)
    {dest other : Usize} (at_ : v.order.val[dest.val]? = some other)
    (place : x.place.val < v.order.val.length) :
    (do
      let one ← Votes.move_to v other x.place
      let two ← Votes.move_to one key dest
      let (y,back) ← Votes.edit two key
      let z ← Vote.step y dir
      Votes.turn_loop (back z) key dir) ⦃ u => Turned g v m a b u ⦄ := by
  have low := (List.getElem?_eq_some_iff.mp read).choose
  have inside := (List.getElem?_eq_some_iff.mp at_).choose
  refine via _ (move_runs h p (h.listed other (List.mem_of_getElem? at_)) place)
    (fun one ok => ?_)
  obtain ⟨first,count,same⟩ := ok
  obtain ⟨x1,read1,l1,r1⟩ := same key.val x read
  refine via _ (move_runs first.tally first.placed (by rw [first.size]; exact low)
    (by rw [count]; exact inside)) (fun two ok => ?_)
  obtain ⟨second,_,same⟩ := ok
  obtain ⟨x2,read2,l2,r2⟩ := same key.val x1 read1
  have low2 : key.val < two.values.val.length := (List.getElem?_eq_some_iff.mp read2).choose
  refine via _ (vote_edit low2) (fun ⟨y,back⟩ ok => ?_)
  obtain ⟨old,rfl⟩ := ok
  cases Option.some.inj (read2.symm.trans old)
  have equal : lead dir x2 = lead dir x := by
    cases dir <;> simp only [lead,l1,l2,r1,r2]
  simp only [uncurry_apply_pair]
  refine via _ (step_runs x2 dir (by rw [equal]; exact more)) (fun z ok => ?_)
  obtain ⟨down,one',two',where_,kept⟩ := ok
  have mem := List.mem_of_getElem? read2
  have marks := second.tally.marks x2 mem
  have next : Turned g two m a b {two with values := RustM3.write two.values key z} := by
    refine ⟨second.tally.write le_rfl le_rfl (one'.trans marks.1) (two'.trans marks.2) ?_,
      second.placed.write ?_,by simp [RustM3.write_val],rfl⟩
    · rw [kept]
      exact second.tally.first x2 mem
    · rw [where_]
      exact second.placed.places x2 mem
  obtain ⟨u,run,done⟩ := finishes (ih _ next.tally next.placed
    (by simpa [RustM3.write_val] using low2) (fun w hit => by
      simp only [RustM3.write_val,List.getElem?_set_self low2,Option.some.injEq] at hit
      subst hit
      omega))
  exact returns run (first.trans (second.trans (next.trans done)))

/-- A turn ends, because every step uses up one mark. -/
theorem turn_runs (dir : Direction) : ∀ (r : Nat) (v : Votes), Tally g v m a b → Placed v →
    key.val < v.values.val.length → (∀ x, v.values.val[key.val]? = some x → lead dir x ≤ r) →
    Votes.turn_loop v key dir ⦃ u => Turned g v m a b u ⦄ := by
  intro r
  induction r with
  | zero =>
    intro v h p low few
    rw [Votes.turn_loop.eq_def]
    refine via _ (vote_runs low) (fun x read => ?_)
    refine via _ (remaining_runs x dir) (fun n eq => ?_)
    have none := few x read
    rw [ite_eq_left (by scalar_tac)]
    exact returns rfl ⟨h,p,rfl,rfl⟩
  | succ r ih =>
    intro v h p low few
    have stay : (Result.ok v : Result Votes) ⦃ u => Turned g v m a b u ⦄ :=
      returns rfl ⟨h,p,rfl,rfl⟩
    rw [Votes.turn_loop.eq_def]
    refine via _ (vote_runs low) (fun x read => ?_)
    refine via _ (remaining_runs x dir) (fun n eq => ?_)
    split
    · exact stay
    next some =>
    have more : lead dir x ≠ 0 := by rw [← eq]; exact fun zero => some (by scalar_tac)
    have mem := List.mem_of_getElem? read
    cases dir with
    | Left =>
      dsimp only
      split
      · exact stay
      next away =>
      have place := (p.places x mem).resolve_left (fun zero => away (by scalar_tac))
      refine via _ (sub_runs _ _) (fun dest _ => ?_)
      simp only [fetch,deref_val,bind_ok]
      cases at_ : v.order.val[dest.val]? with
      | none => exact stay
      | some other =>
        dsimp only
        refine via _ (vote_runs (h.listed other (List.mem_of_getElem? at_))) (fun y _ => ?_)
        refine via _ (remaining_runs y .Left) (fun _ _ => ?_)
        split
        · exact stay
        · exact swap_runs ih h p read (few x read) more at_ place
    | Right =>
      dsimp only
      refine via _ (add_runs _ _) (fun dest next => ?_)
      simp only [fetch,deref_val,bind_ok]
      cases at_ : v.order.val[dest.val]? with
      | none => exact stay
      | some other =>
        have inside := (List.getElem?_eq_some_iff.mp at_).choose
        have size : v.order.val.length ≤ Usize.max := v.order.property
        have place : x.place.val < v.order.val.length := by
          rw [next,Structural.saturated] at inside
          omega
        dsimp only
        refine via _ (vote_runs (h.listed other (List.mem_of_getElem? at_))) (fun y _ => ?_)
        refine via _ (remaining_runs y .Right) (fun _ _ => ?_)
        split
        · exact stay
        · exact swap_runs ih h p read (few x read) more at_ place

end RustM4.Configured.SourceScheduledResolution
