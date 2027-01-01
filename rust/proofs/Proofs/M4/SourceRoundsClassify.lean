import Proofs.M4.SourceRoundsSettle

/-! One classification of a domain. Each of its groups waits for an open
guard or is settled. -/

namespace RustM4.Configured.SourceRounds

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {y : signature.System} {M N P : Nat} {r : signature.rounds.Reading}
  {m : budget.Meter} {d : signature.components.Domain} {k : Key} {ks : Slice Key} {xs : List Key}
  {p : signature.components.Partition}

private theorem unknown_loop_runs (fits : Fit g y) (c : Cells g y r) (parted : Parted xs p) (own : Usize)
    (low : k.val < y.equations.val.length) {e : signature.Equation} (read : y.equations.val[k.val]? = some e) :
    ∀ (rs : List signature.Read) (j : Usize), e.reads.val.drop j.val = rs →
      signature.rounds.Reading.unknown_loop r g y p own k j ⦃ _ => True ⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro j rest
    rw [signature.rounds.Reading.unknown_loop.eq_def]
    step with equation_fit fits low as ⟨e',read',_,_,_⟩
    cases Option.some.inj (read.symm.trans read')
    have none : e.reads.val[j.val]? = none := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    simp only [fetch,deref_val,none,bind_ok]
    exact returns rfl trivial
  | cons x rs ih =>
    intro j rest
    rw [signature.rounds.Reading.unknown_loop.eq_def]
    step with equation_fit fits low as ⟨e',read',_,_,reads⟩
    cases Option.some.inj (read.symm.trans read')
    have at_j : e.reads.val[j.val]? = some x := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    have next := follows j (List.getElem?_eq_some_iff.mp at_j).1 e.reads.property
    have aimed := (reads x (List.mem_of_getElem? at_j)).2.2
    have onward := ih (core.num.Usize.saturating_add j 1#usize) (by rw [next,←List.tail_drop,rest]; rfl)
    have active : (do
        let b ← signature.components.active x (alloc.vec.Vec.deref r.classes)
        if b
        then
          match x.target with
          | .Equation dest => do
            let o ← signature.components.Partition.parent p dest
            let b1 ←
              match o with
              | none => Result.ok false
              | some i => if i = own then Result.ok true else Result.ok false
            if b1
            then signature.rounds.Reading.unknown_loop r g y p own k (core.num.Usize.saturating_add j 1#usize)
            else do
              let b2 ← signature.rounds.Reading.pending r dest
              if b2
              then Result.ok signature.rounds.Delay.Inherited
              else signature.rounds.Reading.unknown_loop r g y p own k (core.num.Usize.saturating_add j 1#usize)
          | .External _ =>
            signature.rounds.Reading.unknown_loop r g y p own k (core.num.Usize.saturating_add j 1#usize)
        else signature.rounds.Reading.unknown_loop r g y p own k (core.num.Usize.saturating_add j 1#usize))
          ⦃ _ => True ⦄ := by
      step with active_runs x _ as ⟨b⟩
      split
      · split
        · rename_i dest _
          step with home_runs parted dest as ⟨o⟩
          flag
          split
          · exact onward
          · step with reading_pending_runs r dest as ⟨b2⟩
            split
            · exact returns rfl trivial
            · exact onward
        · exact onward
      · exact onward
    simp only [fetch,deref_val,at_j,bind_ok,lift]
    split
    · exact active
    · rename_i guard _
      step with open_runs r guard as ⟨b⟩
      split
      · step with reading_relevant_runs c parted aimed as ⟨b1⟩
        split
        · exact returns rfl trivial
        · exact active
      · exact active

/-- What delays an equation. -/
private theorem unknown_runs (fits : Fit g y) (c : Cells g y r) (parted : Parted xs p) (own : Usize)
    (low : k.val < y.equations.val.length) :
    signature.rounds.Reading.unknown r g y p own k ⦃ _ => True ⦄ :=
  unknown_loop_runs fits c parted own low (List.getElem?_eq_getElem low) _ 0#usize rfl

private theorem some_pending_loop_runs (fits : Fit g y) (c : Cells g y r) (parted : Parted xs p) (i : Usize) :
    ∀ (ks : List Key) (it : Iter Key), Rest it ks → (∀ k ∈ ks, k.val < y.equations.val.length) →
      signature.rounds.Reading.some_pending_loop it r g y p i ⦃ _ => True ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it rest low
    rw [signature.rounds.Reading.some_pending_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons k ks ih =>
    intro it rest low
    obtain ⟨it',next,rest'⟩ := more rest
    rw [signature.rounds.Reading.some_pending_loop.eq_def,next,bind_ok]
    step with unknown_runs fits c parted i (low k (by simp)) as ⟨delay⟩
    flag
    split
    · exact ih it' rest' fun k h => low k (by simp [h])
    · exact returns rfl trivial

private theorem wait_loop_runs (b : Bool) : ∀ (ks : List Key) (it : Iter Key) (v : alloc.vec.Vec Bool), Rest it ks →
    signature.rounds.Reading.wait_for_guards_loop it v b ⦃ w => w.val.length = v.val.length ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it v rest
    rw [signature.rounds.Reading.wait_for_guards_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl rfl
  | cons k ks ih =>
    intro it v rest
    obtain ⟨it',next,rest'⟩ := more rest
    rw [signature.rounds.Reading.wait_for_guards_loop.eq_def,next,bind_ok]
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
    cases v.val[k.val]? with
    | none =>
      simp only [RustM3.Slots.untouched]
      exact ih it' v rest'
    | some x => exact WP.spec_mono (ih it' _ rest') fun w same => same.trans (edited_size _ _ _)

/-- A group is marked while a guard of it is open. -/
private theorem wait_runs (fits : Fit g y) (c : Cells g y r) (parted : Parted xs p) (i : Usize)
    (all : ∀ k ∈ ks.val, k.val < y.equations.val.length) :
    signature.rounds.Reading.wait_for_guards r g y p i ks ⦃ _ q => Cells g y q ⦄ := by
  unfold signature.rounds.Reading.wait_for_guards signature.rounds.Reading.some_pending
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  step with some_pending_loop_runs fits c parted i ks.val ⟨ks,0⟩ (rest_start ks) all as ⟨delay⟩
  refine via (fun _ => True) ?_ ?_
  · cases r.consulted with
    | none =>
      simp only [Option.isNone_none,ite_true]
      flag
      exact returns rfl trivial
    | some k => exact returns rfl trivial
  rintro ⟨o,delay1⟩ _
  simp only [uncurry_apply_pair]
  flag
  step with wait_loop_runs _ ks.val ⟨ks,0⟩ r.waiting (rest_start ks) as ⟨w,size⟩
  exact ⟨c.classes,c.cells,c.unassigned,size.trans c.waiting,c.stored⟩

/-- Distinct equations are not more than all equations. -/
theorem domain_few (dom : Domained y d) : d.keys.val.length ≤ y.equations.val.length := by
  have once : (d.keys.val.map UScalar.val).Nodup := dom.once.map fun a b eq => UScalar.eq_of_val_eq eq
  have := (List.subperm_of_subset once (l₂ := List.range y.equations.val.length) (by
    intro i mem
    obtain ⟨k,here,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (dom.low k here))).length_le
  simpa using this

private theorem classify_loop_runs (compose : Composing) (compare : Comparing) (parted : Parted xs p)
    (low : ∀ k ∈ xs, k.val < y.equations.val.length) : ∀ (vs : List (alloc.vec.Vec Key))
      (it : Cursor (alloc.vec.Vec Key)) (g : graph.Graph) (m : budget.Meter) (r : signature.rounds.Reading),
      Rest it.iter vs → it.count.val + vs.length ≤ Usize.max → (∀ v ∈ vs, v ∈ p.groups.val) →
      (vs ≠ [] → 0 < g.patterns.val.length) → Live g s f t R y M N P m r →
      signature.rounds.Reading.classify_loop it r g s y m p.groups p.owners
        ⦃ q h u => Solved M N P y g m h q u ⦄ := by
  intro vs
  induction vs with
  | nil =>
    intro it g m r rest count inside first ok
    rw [signature.rounds.Reading.classify_loop.eq_def,last rest,bind_ok]
    exact returns rfl (ok.stays (.refl m) ok.cells)
  | cons v vs ih =>
    intro it g m r rest count inside first ok
    obtain ⟨it',next,rest',step⟩ := advance rest count
    simp only [List.length_cons] at count
    have all : ∀ k ∈ (alloc.vec.Vec.deref v).val, k.val < y.equations.val.length := by
      intro k mem
      exact low k (parted.member (inside v (by simp)) k (by simpa using mem))
    have onward : ∀ (h : graph.Graph) (u : budget.Meter) (q : signature.rounds.Reading),
        Solved M N P y g m h q u → signature.rounds.Reading.classify_loop it' q h s y u p.groups p.owners
          ⦃ q h u => Solved M N P y g m h q u ⦄ := by
      intro h u q solved
      exact WP.spec_mono (ih it' h u q rest' (by omega) (fun v mem => inside v (by simp [mem]))
        (fun _ => lt_of_lt_of_le (first (by simp)) solved.adds.count) (ok.next solved)) fun _ h => solved.trans h
    rw [signature.rounds.Reading.classify_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with spend_runs m _ as ⟨b,m1,later,_,_⟩
    split
    · step with wait_runs ok.fits ok.cells parted it.count all as ⟨b1,r1,c1⟩
      split
      · exact onward g m1 r1 (ok.stays later c1)
      · step with internal_read_runs ok.fits all as ⟨recursive⟩
        have start := ok.stays later c1
        step with component_runs compose compare (ok.next start) all (first (by simp)) recursive as ⟨r2,g2,m2,solved⟩
        exact onward g2 m2 r2 (start.trans solved)
    · exact returns rfl (ok.stays later ok.cells)

/-- The classification of a domain returns, and it only adds lists. -/
theorem classify_runs (compose : Composing) (compare : Comparing) (ok : Live g s f t R y M N P m r)
    (dom : Domained y d) :
    signature.rounds.Reading.classify r g s y d m ⦃ q h u => Solved M N P y g m h q u ⦄ := by
  have few := domain_few dom
  have reads := ok.room.reads
  have keys := ok.room.keys
  unfold signature.rounds.Reading.classify
  simp only [lift,bind_ok]
  step with groups_runs ok.fits dom (by omega) (by omega) _ false as ⟨p,parted⟩
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine classify_loop_runs compose compare parted dom.low p.groups.val ⟨⟨alloc.vec.Vec.deref p.groups,0⟩,0#usize⟩
    g m _ (by simpa using rest_start (alloc.vec.Vec.deref p.groups)) (by simp) (fun v mem => mem) ?_
    ⟨ok.world,ok.fits,ok.room,ok.shelf,ok.cap,
      ⟨ok.cells.classes,ok.cells.cells,ok.cells.unassigned,ok.cells.waiting,ok.cells.stored⟩⟩
  intro some
  have groups := List.length_pos_iff.mpr some
  have := parted.few
  exact first_list ok.fits (dom.low _ (List.getElem_mem (by omega : 0 < d.keys.val.length)))

end RustM4.Configured.SourceRounds
