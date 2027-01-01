import Proofs.M4.SourceSelectingCounts

/-! The choice of all units, one after the other. Each unit gets its reads, its
boundaries and its answers, until the meter stops or a unit is refused. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceRounds

variable {g h k : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {W D : graph.Instance → Nat} {T M N P a b A B C n : Nat} {own : List graph.Instance}
  {c d e : signature.Selection} {m u v : budget.Meter} {r q : signature.rounds.Reading} {ks : List Key}

theorem Chose.refl (c : signature.Selection) : Chose c c := ⟨rfl,rfl⟩

theorem Chose.trans {a b c : signature.Selection} (x : Chose a b) (y : Chose b c) : Chose a c :=
  ⟨by rw [y.1,x.1],y.2.trans x.2⟩

theorem Chose.count (x : Chose c d) : d.system.equations.val.length = c.system.equations.val.length := by
  simpa using congrArg List.length x.2

/-- The state between two units. `A`, `B` and `C` bound the gates, the reads and the refusals. -/
private structure Going (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map)
    (R : graph.Node → Prop) (W : graph.Instance → Nat) (M N P : Nat) (ks : List Key) (c : signature.Selection)
    (m : budget.Meter) (A B C : Nat) (d : signature.Selection) (h : graph.Graph) (u : budget.Meter)
    (r : signature.rounds.Reading) : Prop where
  live : Live h s f t R d.system M N P u r
  adds : Adds g h
  later : Later m u
  good : Good h d
  filed : Filed h t R W d.system
  chose : Chose c d
  answers : d.answers.val.length = c.answers.val.length
  room : Room d A B
  few : d.refusals.val.length ≤ C
  named : ∀ x ∈ d.refusals.val, Named d.system x
  watched : Watched d.system.equations.val.length ks d

private theorem Going.near (x : Going g s f t R W M N P ks c m A B C d h u r) (near : Near d e) (good : Good h e)
    (filed : Filed h t R W e.system) (later : Later u v) (room : Room e a b) (sum : 4 * b + 1 ≤ Usize.max)
    (watched : Watched d.system.equations.val.length ks e) : Going g s f t R W M N P ks c m a b C e h v r := by
  have count : e.system.equations.val.length = d.system.equations.val.length := by
    simpa using congrArg List.length near.2
  have here : Chose d e := ⟨by rw [near.1],near.2⟩
  have refusals : e.refusals = d.refusals := by rw [near.1]
  have answers : e.answers = d.answers := by rw [near.1]
  refine ⟨⟨x.live.world,good.system,space_near near.2 x.live.room (by have := room.reads; omega),x.live.shelf,
    cap_later x.live.cap later,?_⟩,x.adds,x.later.trans later,good,filed,x.chose.trans here,by rw [answers]; exact x.answers,
    room,by rw [refusals]; exact x.few,?_,by rw [count]; exact watched⟩
  · have cells := x.live.cells
    exact ⟨by rw [count]; exact cells.classes,by rw [count]; exact cells.cells,by rw [count]; exact cells.unassigned,
      by rw [count]; exact cells.waiting,cells.stored⟩
  · intro z mem
    rw [refusals] at mem
    intro j hj
    rw [count]
    exact x.named z mem j hj

private theorem Going.turn (x : Going g s f t R W M N P ks c m A B C d h u r) (y : Turned M N P h d u n e k q v) :
    Going g s f t R W M N P ks c m A B (C + n) e k v q := by
  have same := y.system
  have gates : e.gates = d.gates := by rw [y.frame]
  have here : Chose d e := ⟨by rw [y.frame],by rw [same]⟩
  refine ⟨same ▸ x.live.next y.solved,x.adds.trans y.solved.adds,x.later.trans y.solved.later,
    ⟨by rw [same]; exact x.good.system.adds y.solved.adds,y.stored x.good.answers,by rw [gates]; exact x.good.gates⟩,
    by rw [same]; exact filed_adds y.solved.adds x.filed,x.chose.trans here,y.size.trans x.answers,
    ⟨by rw [gates]; exact x.room.gates,by rw [same]; exact x.room.reads⟩,?_,?_,
    ⟨by rw [same]; exact x.watched.wired,by rw [same]; exact x.watched.guided⟩⟩
  · have := y.few
    have := x.few
    omega
  · rw [same]; exact y.named x.named

/-- Only the ranges, the interruption and the answers differ, and no answer is new. -/
private theorem Going.marked (x : Going g s f t R W M N P ks c m A B C d h u r)
    (frame : e = {d with answers := e.answers, ranges := e.ranges, interrupted := e.interrupted})
    (size : e.answers.val.length = d.answers.val.length) (old : Stocked h e.answers.val) :
    Going g s f t R W M N P ks c m A B C e h u r := by
  have same : e.system = d.system := by rw [frame]
  have gates : e.gates = d.gates := by rw [frame]
  have refusals : e.refusals = d.refusals := by rw [frame]
  exact ⟨same ▸ x.live,x.adds,x.later,⟨by rw [same]; exact x.good.system,old,by rw [gates]; exact x.good.gates⟩,
    by rw [same]; exact x.filed,x.chose.trans ⟨by rw [frame],by rw [same]⟩,size.trans x.answers,
    ⟨by rw [gates]; exact x.room.gates,by rw [same]; exact x.room.reads⟩,by rw [refusals]; exact x.few,
    by rw [same,refusals]; exact x.named,⟨by rw [same]; exact x.watched.wired,by rw [same]; exact x.watched.guided⟩⟩

private theorem Going.mono (x : Going g s f t R W M N P ks c m A B C d h u r) (one : A ≤ a) (two : B ≤ b) (three : C ≤ n) :
    Going g s f t R W M N P ks c m a b n d h u r :=
  ⟨x.live,x.adds,x.later,x.good,x.filed,x.chose,x.answers,⟨x.room.gates.trans one,x.room.reads.trans two⟩,
    x.few.trans three,x.named,x.watched⟩

private theorem record_turn_runs (d : signature.Selection) (i j first : Usize) (o : Option budget.Stop)
    (idle : d.interrupted = none) : signature.select.Selection.record_turn d i j first o
      ⦃ b e => e = {d with ranges := e.ranges, interrupted := e.interrupted} ∧
        (b = true → e.interrupted = none) ∧ (e.interrupted ≠ none → o ≠ none) ⦄ := by
  unfold signature.select.Selection.record_turn
  cases o with
  | none =>
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
    cases slot : d.ranges.val[i.val]? with
    | none =>
      simp only [bind_ok]
      step with refused_runs as ⟨b⟩
      exact ⟨fun _ => idle,fun some => absurd idle some⟩
    | some _ =>
      simp only [bind_ok]
      step with refused_runs as ⟨b⟩
      exact ⟨fun _ => idle,fun some => absurd idle some⟩
  | some reason =>
    dsimp only
    split
    · refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun b _ => ?_
      split
      · exact returns rfl ⟨rfl,fun h => (by cases h),fun some => absurd idle some⟩
      · exact returns rfl ⟨rfl,fun h => (by cases h),fun _ h => (by cases h)⟩
    · exact returns rfl ⟨rfl,fun h => (by cases h),fun some => absurd idle some⟩

private theorem discard_runs (keys : Slice Key) (d : signature.Selection) :
    signature.select.Selection.discard_answers d keys ⦃ e => e = {d with answers := e.answers} ∧
      e.answers.val.length = d.answers.val.length ∧ ∀ a, some a ∈ e.answers.val → some a ∈ d.answers.val ⦄ := by
  have loop : ∀ (xs : List Key) (it : Iter Key) (d : signature.Selection), Rest it xs →
      signature.select.Selection.discard_answers_loop it d ⦃ e => e = {d with answers := e.answers} ∧
        e.answers.val.length = d.answers.val.length ∧ ∀ a, some a ∈ e.answers.val → some a ∈ d.answers.val ⦄ := by
    intro xs
    induction xs with
    | nil =>
      intro it d rest
      rw [signature.select.Selection.discard_answers_loop.eq_def,exhausted rest,bind_ok]
      exact returns rfl ⟨rfl,rfl,fun _ h => h⟩
    | cons k xs ih =>
      intro it d rest
      obtain ⟨j,next,tail⟩ := more rest
      rw [signature.select.Selection.discard_answers_loop.eq_def,next,bind_ok]
      simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
      cases slot : d.answers.val[k.val]? with
      | none =>
        simp only [RustM3.Slots.untouched]
        exact ih j d tail
      | some o =>
        refine WP.spec_mono (ih j _ tail) ?_
        rintro e ⟨frame,size,old⟩
        refine ⟨frame,size.trans (edited_size _ _ _),fun a mem => ?_⟩
        have kept := written_all (v := d.answers) (i := k) (x := none) (P := fun z => ∀ a, z = some a → some a ∈ d.answers.val)
          (fun z hz a eq => eq ▸ hz) (fun a eq => by cases eq)
        exact kept _ (old a mem) a rfl
  unfold signature.select.Selection.discard_answers
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact loop keys.val _ d (by simpa using rest_start keys)

private theorem ranges_runs : ∀ (xs : List (alloc.vec.Vec Key)) (it : Iter (alloc.vec.Vec Key))
    (v : alloc.vec.Vec (Option (Usize × Usize × Usize))), Rest it xs → v.val.length + xs.length ≤ Usize.max →
      signature.select.Selection.select_loop0 it v ⦃ _v => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest _
    rw [signature.select.Selection.select_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons x xs ih =>
    intro it v rest fit
    obtain ⟨j,next,tail⟩ := more rest
    simp only [List.length_cons] at fit
    rw [signature.select.Selection.select_loop0.eq_def,next,bind_ok]
    obtain ⟨w,push,grown⟩ := RustM2.push v none (by omega)
    simp only [uncurry_apply_pair,push,bind_ok]
    exact ih j w tail (by rw [grown]; simp; omega)

private theorem turns_runs (p : Planted g s t R W) (units : Units s c.system own)
    (ids : ks = c.system.units.val.flatMap fun v => v.val) (known : Usize) (order : alloc.vec.Vec Usize) :
    ∀ (is : List Usize) (j : Usize) (d : signature.Selection) (h : graph.Graph) (u : budget.Meter)
      (r : signature.rounds.Reading) (A B C : Nat), order.val.drop j.val = is →
      (∀ i ∈ is, i.val < c.system.units.val.length) → Going g s f t R W M N P ks c m A B C d h u r →
      d.interrupted = none → A + 4 * cost W c.system is ≤ Usize.max → 4 * (B + 4 * cost W c.system is) + 1 ≤ Usize.max →
      C + 2 * width c.system is ≤ Usize.max →
      signature.select.Selection.select_loop1 d h s f t u known r order j ⦃ d' h' u' r' =>
        Going g s f t R W M N P ks c m (A + 4 * cost W c.system is) (B + 4 * cost W c.system is)
          (C + 2 * width c.system is) d' h' u' r' ∧ (d'.interrupted ≠ none → u'.failure ≠ none) ⦄ := by
  intro is
  induction is with
  | nil =>
    intro j d h u r A B C rest _ x idle _ _ _
    have out : order.val[j.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      have := congrArg List.length rest
      simp only [List.length_drop,List.length_nil] at this
      omega
    rw [signature.select.Selection.select_loop1.eq_def]
    simp only [deref_val,fetch,out,bind_ok]
    exact returns rfl ⟨by simpa [cost,width] using x,fun some => absurd idle some⟩
  | cons i is ih =>
    intro j d h u r A B C rest stored x idle fit space few
    have at_j : order.val[j.val]? = some i := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    have less : j.val < order.val.length := (List.getElem?_eq_some_iff.mp at_j).1
    have next := follows j less order.property
    have inside := stored i (by simp)
    obtain ⟨set,unit⟩ : ∃ v, c.system.units.val[i.val]? = some v := ⟨_,List.getElem?_eq_getElem inside⟩
    have mem := List.mem_of_getElem? unit
    have same : d.system.units = c.system.units := by rw [x.chose.1]
    have count := x.chose.count
    have paid : cost W c.system (i::is) = (set.val.map fun k => W (home c.system k)).sum + cost W c.system is := by
      simp [cost,unit]
    have wide : width c.system (i::is) = set.val.length + width c.system is := by simp [width,unit]
    rw [paid] at fit space ⊢
    rw [wide] at few ⊢
    have part := units.part mem
    rw [signature.select.Selection.select_loop1.eq_def]
    simp only [deref_val,fetch,at_j,bind_ok,same,unit]
    step with copy_runs as ⟨keys,eq⟩
    have eq : (alloc.vec.Vec.deref keys).val = set.val := by rw [deref_val,eq,deref_val]
    have low : ∀ k ∈ (alloc.vec.Vec.deref keys).val, k ∈ ks ∧ k.val < d.system.equations.val.length := by
      intro k hk
      rw [eq] at hk
      exact ⟨ids ▸ List.mem_flatMap.mpr ⟨set,mem,hk⟩,by rw [count]; exact part.low k hk⟩
    have sum : (((alloc.vec.Vec.deref keys).val.map (home d.system)).map W).sum = (set.val.map fun k => W (home c.system k)).sum := by
      rw [eq,List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      change W (home d.system k) = _
      rw [home_kept x.chose.2]
    generalize (set.val.map fun k => W (home c.system k)).sum = z at sum fit space ⊢
    obtain ⟨⟨d1,u1⟩,survey,passed⟩ := finishes (survey_runs (keys := alloc.vec.Vec.deref keys) x.live.world
      (shelf_lists x.live.shelf) (planted_adds x.adds p) (homes_owned fun k hk => (low k hk).2) x.good x.filed x.room
      (by rw [sum]; omega)
      (by rw [sum]; omega) u)
    have room := passed.room
    rw [sum] at room
    have watched := survey_sound x.watched (alloc.vec.Vec.deref keys) u _ survey
    have x1 := x.near (a := A + 4 * z)
      (b := B + 4 * z) passed.near passed.good passed.filed passed.later room (by omega) watched
    have idle1 : d1.interrupted = none := by rw [passed.near.1]; exact idle
    have size1 : d1.system.equations.val.length = d.system.equations.val.length := by
      simpa using congrArg List.length passed.near.2
    rw [survey]
    simp only [bind_ok,uncurry_apply_pair]
    have borders : (if i != 0#usize then signature.select.Selection.boundaries d1 s (alloc.vec.Vec.deref keys) i
        else if known != 0#usize then signature.select.Selection.boundaries d1 s (alloc.vec.Vec.deref keys) i
        else Result.ok d1) ⦃ e => Bordered h d1.system.equations.val.length ks d1 e ⦄ := by
      have run := boundaries_runs (ks := ks) x1.live.world x1.good (keys := alloc.vec.Vec.deref keys)
        (fun k hk => by rw [size1]; exact low k hk) x1.watched.guided i
      split
      · exact run
      · split
        · exact run
        · exact returns rfl ⟨x1.good,.refl d1,rfl,rfl,rfl,le_refl _,x1.watched.guided⟩
    refine via _ borders fun d2 bordered => ?_
    have x2 := x1.near (a := A + 4 * z)
      (b := B + 4 * z) bordered.near bordered.good
      (fun i v read => x1.filed i v (by rw [←bordered.rows]; exact read)) (.refl u1)
      ⟨by rw [bordered.gates]; exact room.gates,bordered.reads.trans room.reads⟩ (by omega)
      ⟨by rw [bordered.near.1]; exact x1.watched.wired,bordered.guided⟩
    have idle2 : d2.interrupted = none := by rw [bordered.near.1]; exact idle1
    have size2 : d2.system.equations.val.length = c.system.equations.val.length := x2.chose.count
    have width' : (alloc.vec.Vec.deref keys).val.length = set.val.length := congrArg List.length eq
    have have2 := x2.few
    step with unit_runs x2.live (keys := alloc.vec.Vec.deref keys)
      ⟨by rw [eq]; exact part.once,fun k hk => by rw [size2,←count]; exact (low k hk).2⟩
      (by rw [width']; omega) as ⟨d3,h3,q,u3,turned⟩
    rw [width'] at turned
    have x3 := x2.turn turned
    have idle3 : d3.interrupted = none := by rw [turned.frame]; exact idle2
    step with record_turn_runs d3 i j (alloc.vec.Vec.len d.refusals) u3.failure idle3 as ⟨go,d4,frame,clean,stop⟩
    have x4 := x3.marked (e := d4) (by rw [frame]) (by rw [frame]) (by rw [frame]; exact x3.good.answers)
    cases go with
    | true =>
      simp only [ite_true,lift,bind_ok]
      refine WP.spec_mono (ih (core.num.Usize.saturating_add j 1#usize) d4 h3 u3 q _ _ _
        (by rw [next,←List.tail_drop,rest]; rfl) (fun i h => stored i (by simp [h])) x4 (clean rfl)
        (by omega) (by omega) (by omega)) ?_
      rintro ⟨d5,h5,u5,q5⟩ ⟨x5,out⟩
      exact ⟨x5.mono (by omega) (by omega) (by omega),out⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      have ends := x4.mono (a := A + 4 * (z + cost W c.system is))
        (b := B + 4 * (z + cost W c.system is))
        (n := C + 2 * (set.val.length + width c.system is)) (by omega) (by omega) (by omega)
      cases failed : u3.failure with
      | some _ =>
        tested
        step with discard_runs as ⟨d5,frame5,size5,old⟩
        refine ⟨ends.marked (by rw [frame5]) size5 fun a mem => x4.good.answers a (old a mem),fun some => stop ?_⟩
        rw [frame5] at some
        exact some
      | none =>
        tested
        exact returns rfl ⟨ends,stop⟩

/-- **The selection of all units returns for every meter.** -/
theorem source_selected (begun : Begun g s f t R W D T M N P a b own c m) :
    signature.select.Selection.select c g s f t m ⦃ d h u => Picked g t R W M N P a b own c m d h u ⦄ := by
  have room := begun.room
  have space := begun.space.keys
  have units := begun.units
  unfold signature.select.Selection.select
  simp only [lift,bind_ok]
  step with scale_runs as ⟨n⟩
  step with allocate_runs as ⟨paid,u,later,_,unpaid⟩
  cases paid with
  | false =>
    exact returns rfl ⟨.refl g,later,begun.shelf,cap_later begun.cap later,begun.good,begun.filed,
      ⟨by have := room.gates; omega,by have := room.reads; omega⟩,.refl c,rfl,
      ⟨by rw [begun.refusals]; simp,by rw [begun.refusals]; simp⟩,fun some => absurd begun.idle.2 some⟩
  | true =>
    simp only [ite_true]
    step with reading_new_runs (g := g) (y := c.system) as ⟨r,cells⟩
    simp only [core.slice.Slice.iter,bind_ok]
    step with ranges_runs c.system.units.val ⟨alloc.vec.Vec.deref c.system.units,0⟩ c.ranges
      (by simpa using rest_start (alloc.vec.Vec.deref c.system.units))
      (by rw [begun.ranges]; have := c.system.units.property; simp) as ⟨v⟩
    step with order_runs begun.furnished begun.world.levels begun.steps begun.first as ⟨order,once,low⟩
    have most := units.cost_le (W := W) once low
    have wide := units.width_le once low
    have gates := begun.gates
    have reads := begun.reads
    have start : Going g s f t R W M N P (c.system.units.val.flatMap fun v => v.val) c m a b 0 {c with ranges := v} g u r :=
      ⟨⟨begun.world,begun.good.system,begun.space,begun.shelf,cap_later begun.cap later,cells⟩,.refl g,later,
        ⟨begun.good.system,begun.good.answers,begun.good.gates⟩,begun.filed,⟨rfl,rfl⟩,rfl,⟨room.gates,room.reads⟩,
        by change c.refusals.val.length ≤ 0; rw [begun.refusals]; simp,
        by change ∀ x ∈ c.refusals.val, _; rw [begun.refusals]; simp,
        ⟨fun k mem => begun.good.system.known _ mem,fun k hk e read r mem => by
          obtain ⟨v,one,two⟩ := List.mem_flatMap.mp hk
          rw [begun.fresh v one k two e read] at mem
          cases mem⟩⟩
    step with turns_runs begun.planted units rfl c.system.earlier order order.val 0#usize _ g u r a b 0 (by simp)
      (fun i mem => by have := low i mem; have := units.count; omega) start begun.idle.2 (by omega) (by omega)
      (by omega) as ⟨d,h,u',q,going,stop⟩
    have last := going.mono (a := a + 4 * (own.map W).sum) (b := b + 4 * (own.map W).sum)
      (n := 2 * c.system.equations.val.length) (by omega) (by omega) (by omega)
    exact ⟨last.adds,last.later,last.live.shelf,last.live.cap,⟨last.good.system,last.good.answers,last.good.gates⟩,
      last.filed,⟨last.room.gates,last.room.reads⟩,last.chose.trans ⟨rfl,rfl⟩,last.answers,
      ⟨by rw [last.chose.count]; exact last.few,last.named⟩,stop⟩

end RustM4.Configured.SourceSelecting
