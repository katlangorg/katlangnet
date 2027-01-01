import Proofs.M4.SourceChoosingLists

/-! The tables of a reading. Every edit keeps their sizes, and all their
answers are stored lists. -/

namespace RustM4.Configured.SourceRounds

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g : graph.Graph} {y : signature.System} {r : signature.rounds.Reading} {k : Key}
  {ks : Slice Key}

/-- A graph whose system has an equation has a list. -/
theorem first_list (fits : Fit g y) (low : k.val < y.equations.val.length) : 0 < g.patterns.val.length :=
  Nat.zero_lt_of_lt (fits.owners _ (List.getElem_mem low)).2

/-- The answers of a list are stored. -/
def Stocked (g : graph.Graph) (xs : List (Option signature.Answer)) : Prop := ∀ a, some a ∈ xs → Shelved g a

theorem Stocked.adds {h : graph.Graph} {xs : List (Option signature.Answer)} (ok : Stocked g xs)
    (a : Adds g h) : Stocked h xs := fun x mem => (ok x mem).adds a

theorem Stocked.more {xs : List (Option signature.Answer)} (ok : Stocked g xs) {o : Option signature.Answer}
    (new : ∀ a, o = some a → Shelved g a) : Stocked g (xs ++ [o]) := by
  intro a mem
  rcases List.mem_append.mp mem with old | last
  · exact ok a old
  · exact new a (List.mem_singleton.mp last).symm

private theorem new_loop_runs : ∀ (es : List signature.Equation) (it : Iter signature.Equation)
    (a : alloc.vec.Vec Bool) (b : alloc.vec.Vec (Option signature.Answer)) (c d : alloc.vec.Vec Bool) (n : Nat),
    Rest it es → a.val.length = n → b.val.length = n → c.val.length = n → d.val.length = n →
    n + es.length ≤ Usize.max → (∀ x, some x ∉ b.val) →
    signature.rounds.Reading.new_loop it a b c d ⦃ a' b' c' d' => a'.val.length = n + es.length ∧
      b'.val.length = n + es.length ∧ c'.val.length = n + es.length ∧ d'.val.length = n + es.length ∧
      ∀ x, some x ∉ b'.val ⦄ := by
  intro es
  induction es with
  | nil =>
    intro it a b c d n rest h1 h2 h3 h4 room blank
    rw [signature.rounds.Reading.new_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨h1,h2,h3,h4,blank⟩
  | cons e es ih =>
    intro it a b c d n rest h1 h2 h3 h4 room blank
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room ⊢
    obtain ⟨b1,push2,grown2⟩ := RustM2.push b none (by omega)
    obtain ⟨d1,push4,grown4⟩ := RustM2.push d false (by omega)
    obtain ⟨c1,push3,grown3⟩ := RustM2.push c false (by omega)
    obtain ⟨a1,push1,grown1⟩ := RustM2.push a false (by omega)
    rw [signature.rounds.Reading.new_loop.eq_def,next,bind_ok]
    simp only [push1,push2,push3,push4,bind_ok]
    rw [show n + (es.length + 1) = (n + 1) + es.length by omega]
    exact ih it' a1 b1 c1 d1 (n+1) rest' (by simp [grown1,h1]) (by simp [grown2,h2]) (by simp [grown3,h3])
      (by simp [grown4,h4]) (by omega) (by simpa [grown2] using blank)

/-- A new reading has empty tables of the right size. -/
theorem reading_new_runs : signature.rounds.Reading.new y ⦃ r => Cells g y r ⦄ := by
  unfold signature.rounds.Reading.new
  simp only [core.slice.Slice.iter,bind_ok]
  step with new_loop_runs y.equations.val ⟨alloc.vec.Vec.deref y.equations,0⟩ (alloc.vec.Vec.new _)
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0
    (by simpa using rest_start (alloc.vec.Vec.deref y.equations)) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) as ⟨a,b,c,d,h1,h2,h3,h4,blank⟩
  exact ⟨by simpa using h1,by simpa using h2,by simpa using h3,by simpa using h4,
    fun x mem => absurd mem (blank x)⟩

theorem reading_get_runs (c : Cells g y r) (low : k.val < y.equations.val.length) :
    signature.rounds.Reading.get r k ⦃ o => ∀ a, o = some a → Shelved g a ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, r.cells.val[k.val]? = some x := ⟨_,List.getElem?_eq_getElem (c.cells ▸ low)⟩
  exact returns (x := x) (by unfold signature.rounds.Reading.get; simp [fetch,deref_val,read])
    (fun a eq => c.stored a (eq ▸ List.mem_of_getElem? read))

private theorem snapshot_loop_runs (c : Cells g y r) : ∀ (xs : List Key) (it : Iter Key)
    (v : alloc.vec.Vec (Option signature.Answer)), Rest it xs → (∀ k ∈ xs, k.val < y.equations.val.length) →
    v.val.length + xs.length ≤ Usize.max → Stocked g v.val →
    signature.rounds.Reading.snapshot_loop it r v ⦃ w => w.val.length = v.val.length + xs.length ∧
      Stocked g w.val ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest low room ok
    rw [signature.rounds.Reading.snapshot_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨by simp,ok⟩
  | cons k xs ih =>
    intro it v rest low room ok
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room ⊢
    rw [signature.rounds.Reading.snapshot_loop.eq_def,next,bind_ok]
    step with reading_get_runs c (low k (by simp)) as ⟨o,stored⟩
    obtain ⟨w,push,grown⟩ := RustM2.push v o (by omega)
    rw [push,bind_ok]
    refine WP.spec_mono (ih it' w rest' (fun k h => low k (by simp [h])) (by rw [grown]; simp; omega)
      (by rw [grown]; exact ok.more stored)) ?_
    rintro z ⟨size,ok'⟩
    rw [grown] at size
    exact ⟨by simp at size; omega,ok'⟩

/-- A snapshot has one stored answer for each key. -/
theorem reading_snapshot_runs (c : Cells g y r) (all : ∀ k ∈ ks.val, k.val < y.equations.val.length) :
    signature.rounds.Reading.snapshot r ks ⦃ v => v.val.length = ks.val.length ∧
      ∀ a, some a ∈ v.val → Shelved g a ⦄ := by
  unfold signature.rounds.Reading.snapshot
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine WP.spec_mono (snapshot_loop_runs c ks.val ⟨ks,0⟩ (alloc.vec.Vec.new _) (rest_start ks) all (by simp)
    (by intro a mem; simp at mem)) ?_
  rintro v ⟨size,ok⟩
  exact ⟨by simpa using size,ok⟩

/-- One cell changes. -/
private theorem put_runs (c : Cells g y r) (k : Key) {o : Option signature.Answer}
    (ok : ∀ a, o = some a → Shelved g a) : signature.rounds.Reading.set r k o ⦃ q => Cells g y q ⦄ := by
  unfold signature.rounds.Reading.set
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
  cases r.cells.val[k.val]? with
  | none =>
    refine returns rfl ?_
    simp only [RustM3.Slots.untouched]
    exact c
  | some x =>
    exact returns rfl ⟨c.classes,(edited_size _ _ _).trans c.cells,c.unassigned,c.waiting,fun a mem =>
      written_all (P := fun z => ∀ a, z = some a → Shelved g a) (v := r.cells) (i := k) (x := o)
        (fun z hz a eq => c.stored a (eq ▸ hz)) ok (some a) mem a rfl⟩

private theorem marked {v : alloc.vec.Vec Bool} {n : Nat} (size : v.val.length = n) (k : Usize) (b : Bool) :
    (⟨v.slice.set_opt k (some b)⟩ : alloc.vec.Vec Bool).val.length = n := (edited_size _ _ _).trans size

/-- The class of an equation changes. -/
theorem reading_fix_runs (c : Cells g y r) (k : Key) (o : Option Bool) :
    signature.rounds.Reading.fix r k o ⦃ q => Cells g y q ⦄ := by
  unfold signature.rounds.Reading.fix
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
  refine via (fun p => p.1.val.length = y.equations.val.length ∧ p.2 = o) ?_ ?_
  · cases r.classes.val[k.val]? with
    | none =>
      simp only [RustM3.Slots.untouched]
      exact returns rfl ⟨c.classes,rfl⟩
    | some x =>
      refine via (fun v => v.val.length = y.equations.val.length) ?_ fun v size => returns rfl ⟨size,rfl⟩
      split
      · exact returns rfl (marked c.classes _ _)
      · split <;> exact returns rfl (marked c.classes _ _)
  · rintro ⟨v,p⟩ ⟨size,rfl⟩
    cases r.unassigned.val[k.val]? with
    | none =>
      simp only [RustM3.Slots.untouched]
      exact returns rfl ⟨size,c.cells,c.unassigned,c.waiting,c.stored⟩
    | some x => exact returns rfl ⟨size,c.cells,marked c.unassigned _ _,c.waiting,c.stored⟩

theorem reading_final_runs (c : Cells g y r) (k : Key) {o : Option signature.Answer}
    (ok : ∀ a, o = some a → Shelved g a) :
    signature.rounds.Reading.make_final r k o ⦃ q => Cells g y q ⦄ := by
  have waits : ∀ q : signature.rounds.Reading, Cells g y q → (do
      let (s,back) ← lift (alloc.vec.Vec.deref_mut q.waiting)
      let (o,back1) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool) s k
      match o with
      | none => Result.ok {q with waiting := back (back1 none)}
      | some _ => Result.ok {q with waiting := back (back1 (some false))}) ⦃ q => Cells g y q ⦄ := by
    intro q c
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
    cases q.waiting.val[k.val]? with
    | none =>
      simp only [RustM3.Slots.untouched]
      exact returns rfl c
    | some x => exact returns rfl ⟨c.classes,c.cells,c.unassigned,marked c.waiting _ _,c.stored⟩
  unfold signature.rounds.Reading.make_final
  step with put_runs c k ok as ⟨q,c1⟩
  cases o with
  | none =>
    step with reading_fix_runs c1 k as ⟨q2,c2⟩
    exact waits q2 c2
  | some a =>
    unfold signature.rounds.nonempty
    simp only [bind_ok]
    split
    · step with reading_fix_runs c1 k as ⟨q2,c2⟩
      exact waits q2 c2
    · step with reading_fix_runs c1 k as ⟨q2,c2⟩
      exact waits q2 c2

theorem reading_pending_runs (r : signature.rounds.Reading) (k : Key) :
    signature.rounds.Reading.pending r k ⦃ _ => True ⦄ := by
  unfold signature.rounds.Reading.pending
  simp only [fetch,bind_ok]
  repeat' first | split | exact returns rfl trivial

theorem open_runs (r : signature.rounds.Reading) (k : Key) :
    signature.rounds.Reading.is_unassigned r k ⦃ _ => True ⦄ := by
  unfold signature.rounds.Reading.is_unassigned
  simp only [fetch,bind_ok]
  repeat' first | split | exact returns rfl trivial

theorem home_runs {xs : List Key} {p : signature.components.Partition} (parted : Parted xs p) (k : Key) :
    signature.components.Partition.parent p k ⦃ _ => True ⦄ := by
  unfold signature.components.Partition.parent
  step with looked parted.owners as ⟨o⟩
  split <;> exact returns rfl trivial

theorem reading_relevant_runs (_c : Cells g y r) {xs : List Key} {p : signature.components.Partition}
    (parted : Parted xs p) {x : signature.Target} (aimed : Aimed g y.equations.val.length x) :
    signature.rounds.Reading.relevant r g p x ⦃ _ => True ⦄ := by
  unfold signature.rounds.Reading.relevant
  cases x with
  | Equation e =>
    dsimp only
    step with home_runs parted e as ⟨o⟩
    cases o with
    | none =>
      simp only [Option.isNone_none,ite_true,fetch,bind_ok]
      repeat' first | split | exact returns rfl trivial
    | some i => exact returns rfl trivial
  | External ps => exact requires_low aimed

private theorem recursive_loop_runs (k : Key) (cs : Slice Bool) : ∀ (rs : List signature.Read)
    (it : Iter signature.Read), Rest it rs →
      signature.rounds.recursive_read_loop it k cs ⦃ _ => True ⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro it rest
    rw [signature.rounds.recursive_read_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons x rs ih =>
    intro it rest
    obtain ⟨it',next,rest'⟩ := more rest
    rw [signature.rounds.recursive_read_loop.eq_def,next,bind_ok]
    step with active_runs x cs as ⟨b⟩
    split
    · refine via (fun p => p.1 = k ∧ p.2.1 = it') ?_ ?_
      · split
        · split <;> (rw [bind_ok]; refine returns rfl ?_; exact ⟨rfl,rfl⟩)
        · refine returns rfl ?_; exact ⟨rfl,rfl⟩
      · rintro ⟨k1,it1,b1⟩ ⟨eq1,eq2⟩
        dsimp only at eq1 eq2
        subst eq1 eq2
        simp only [uncurry_apply_pair]
        split
        · exact returns rfl trivial
        · exact ih it1 rest'
    · exact ih it' rest'

/-- Whether a group reads itself. -/
theorem internal_read_runs (fits : Fit g y) (all : ∀ k ∈ ks.val, k.val < y.equations.val.length)
    (cs : Slice Bool) : signature.rounds.has_internal y ks cs ⦃ _ => True ⦄ := by
  unfold signature.rounds.has_internal
  dsimp only
  split
  · exact returns rfl trivial
  · simp only [fetch,bind_ok]
    split
    · exact returns rfl trivial
    · rename_i k read
      step with equation_fit fits (all k (List.mem_of_getElem? read)) as ⟨e,_,_,_,_⟩
      unfold signature.rounds.recursive_read
      simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
      exact recursive_loop_runs k cs _ _ (rest_start _)

private theorem reset_loop_runs {o : Option signature.Answer} (ok : ∀ a, o = some a → Shelved g a) :
    ∀ (xs : List Key) (it : Iter Key) (r : signature.rounds.Reading), Rest it xs → Cells g y r →
      signature.rounds.Reading.reset_loop it r o ⦃ q => Cells g y q ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r rest c
    rw [signature.rounds.Reading.reset_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl c
  | cons k xs ih =>
    intro it r rest c
    obtain ⟨it',next,rest'⟩ := more rest
    rw [signature.rounds.Reading.reset_loop.eq_def,next,bind_ok]
    step with put_runs c k ok as ⟨q,c1⟩
    exact ih it' q rest' c1

/-- All these cells get one answer. -/
theorem reset_runs (c : Cells g y r) (ks : Slice Key) {o : Option signature.Answer}
    (ok : ∀ a, o = some a → Shelved g a) :
    signature.rounds.Reading.reset r ks o ⦃ q => Cells g y q ⦄ := by
  unfold signature.rounds.Reading.reset
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact reset_loop_runs ok _ _ r (rest_start ks) c

private theorem install_loop_runs {vs : Slice (Option signature.Answer)} (ok : Stocked g vs.val) :
    ∀ (xs : List Key) (it : Cursor Key) (r : signature.rounds.Reading), Rest it.iter xs →
      it.count.val + xs.length ≤ Usize.max → Cells g y r →
      signature.rounds.Reading.install_loop it r vs ⦃ q => Cells g y q ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r rest count c
    rw [signature.rounds.Reading.install_loop.eq_def,last rest,bind_ok]
    exact returns rfl c
  | cons k xs ih =>
    intro it r rest count c
    obtain ⟨it',next,rest',step⟩ := advance rest count
    simp only [List.length_cons] at count
    rw [signature.rounds.Reading.install_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,fetch,bind_ok]
    cases read : vs.val[it.count.val]? with
    | none => exact ih it' r rest' (by omega) c
    | some o =>
      dsimp only
      step with put_runs c k (o := o) (fun a eq => ok a (eq ▸ List.mem_of_getElem? read)) as ⟨q,c1⟩
      exact ih it' q rest' (by omega) c1

/-- These cells get the values of a list. -/
theorem install_runs (c : Cells g y r) (ks : Slice Key) {vs : Slice (Option signature.Answer)}
    (ok : Stocked g vs.val) : signature.rounds.Reading.install r ks vs ⦃ q => Cells g y q ⦄ := by
  unfold signature.rounds.Reading.install
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  exact install_loop_runs ok ks.val ⟨⟨ks,0⟩,0#usize⟩ r (rest_start ks) (by simp) c

end RustM4.Configured.SourceRounds
