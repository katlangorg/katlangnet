import Proofs.M4.SourceRoundsTables

/-! The rounds of one group. An equation pays for its reads before it
composes a list, so the meter is clean there and the lists are few. A group
settles because each complete round spends work. -/

namespace RustM4.Configured.SourceRounds

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {y : signature.System} {M N P : Nat} {r q : signature.rounds.Reading}
  {m u : budget.Meter} {k : Key} {ks : Slice Key}

/-- The work that a meter still allows. -/
def spare (m : budget.Meter) : Nat := m.max_work.val - m.work.val

theorem spare_le (l : Later m u) : spare u ≤ spare m := by
  have := l.work
  unfold spare
  rw [l.max_work]
  omega

/-- A paid charge leaves less work. -/
theorem charge_runs (m : budget.Meter) {n : Usize} (some : n.val ≠ 0) :
    budget.Meter.spend m n ⦃ b u => Later m u ∧ (b = true → u.failure = none ∧ spare u < spare m) ⦄ := by
  step with spend_runs m n as ⟨b,u,later,paid,_⟩
  refine ⟨later,fun yes => ?_⟩
  obtain ⟨clean,sum,low⟩ := paid yes
  have low := low some
  refine ⟨clean,?_⟩
  unfold spare
  rw [later.max_work]
  omega

private theorem cap_later (c : Cap P g m) (l : Later m u) : Cap P g u := by
  refine ⟨fun clean => ?_,c.2⟩
  have few := c.1 (l.clean clean)
  have more := l.storage
  rw [l.max_storage]
  omega

/-- What the search keeps true: the program, room for new lists, the meter
and the tables. -/
structure Live (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map)
    (R : graph.Node → Prop) (y : signature.System) (M N P : Nat) (m : budget.Meter)
    (r : signature.rounds.Reading) : Prop where
  world : World g s f t R
  fits : Fit g y
  room : Space g y M N P
  shelf : Shelf g M N
  cap : Cap P g m
  cells : Cells g y r

theorem Live.next (a : Live g s f t R y M N P m r) (b : Solved M N P y g m h q u) :
    Live h s f t R y M N P u q :=
  ⟨a.world.adds b.adds,a.fits.adds b.adds,a.room.adds a.shelf a.fits b.adds,b.shelf,b.cap,b.cells⟩

/-- Nothing but the meter and the tables changed. -/
theorem Live.stays (a : Live g s f t R y M N P m r) (l : Later m u) (c : Cells g y q) :
    Solved M N P y g m g q u := ⟨.refl g,l,a.shelf,cap_later a.cap l,c⟩

private theorem answer_runs {ps : graph.Patterns} (low : ps.val < g.patterns.val.length) :
    signature.shapes.answer g ps ⦃ a => Shelved g a ⦄ := by
  unfold signature.shapes.answer
  step with requires_low low as ⟨b⟩
  exact ⟨low,low⟩

private theorem target_runs (c : Cells g y r) {x : signature.Target} (aimed : Aimed g y.equations.val.length x) :
    signature.rounds.Reading.target r g x ⦃ o => ∀ a, o = some a → Shelved g a ⦄ := by
  unfold signature.rounds.Reading.target
  cases x with
  | Equation e => exact reading_get_runs c aimed
  | External ps =>
    dsimp only
    step with answer_runs aimed as ⟨a,ok⟩
    intro b eq
    cases eq
    exact ok

private theorem demands_loop_runs (c : Cells g y r) : ∀ (rs : List signature.Read) (it : Iter signature.Read)
    (m : budget.Meter) (v : alloc.vec.Vec signature.Answer) (x : scope.Index Unit) (n : Nat), Rest it rs →
    (∀ a ∈ rs, Aimed g y.equations.val.length a.target) → Aligned x → x.entries.val.length ≤ n →
    v.val.length ≤ n → n + rs.length ≤ Usize.max → (∀ a ∈ v.val, Shelved g a) →
    signature.rounds.Reading.demands_loop it r g m v x ⦃ o u => Later m u ∧ ∀ w, o = some w →
      (∀ a ∈ w.val, Shelved g a) ∧ (m.failure = none → u.failure = none) ⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro it m v x n rest aimed table few less room ok
    rw [signature.rounds.Reading.demands_loop.eq_def,exhausted rest,bind_ok]
    refine returns rfl ⟨.refl m,fun w eq => ?_⟩
    cases eq
    exact ⟨ok,id⟩
  | cons a rs ih =>
    intro it m v x n rest aimed table few less room ok
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room
    have later : ∀ b ∈ rs, Aimed g y.equations.val.length b.target := fun b h => aimed b (by simp [h])
    rw [signature.rounds.Reading.demands_loop.eq_def,next,bind_ok]
    step with active_runs a _ as ⟨b⟩
    split
    · step with noted table a.identity 0#usize () (by omega) as ⟨new,x1,table1,size⟩
      split
      · step with target_runs c (aimed a (by simp)) as ⟨o,known⟩
        cases o with
        | none => exact returns rfl ⟨.refl m,by simp⟩
        | some d =>
          have low := known d rfl
          dsimp only
          step with items_low low.2 as ⟨v1,_⟩
          simp only [lift,bind_ok]
          step with read_runs m _ as ⟨paid,u,later1,clean,_⟩
          split
          · rename_i yes
            have keep : ∀ (w : alloc.vec.Vec signature.Answer), w.val.length ≤ n + 1 →
                (∀ a ∈ w.val, Shelved g a) →
                signature.rounds.Reading.demands_loop it' r g u w x1 ⦃ o u' => Later m u' ∧
                  ∀ w, o = some w → (∀ a ∈ w.val, Shelved g a) ∧ (m.failure = none → u'.failure = none) ⦄ := by
              intro w small good
              refine WP.spec_mono (ih it' u w x1 (n+1) rest' later table1 (by omega) small (by omega) good) ?_
              rintro ⟨o,u'⟩ ⟨later2,out⟩
              exact ⟨later1.trans later2,fun w eq => ⟨(out w eq).1,fun _ => (out w eq).2 (clean yes).1⟩⟩
            split
            · obtain ⟨w,push,grown⟩ := RustM2.push v d (by omega)
              rw [push,bind_ok]
              refine keep w (by rw [grown]; simp; omega) ?_
              intro a mem
              rw [grown] at mem
              rcases List.mem_append.mp mem with old | last
              · exact ok a old
              · exact List.mem_singleton.mp last ▸ low
            · exact keep v (by omega) ok
          · exact returns rfl ⟨later1,by simp⟩
      · exact ih it' m v x1 (n+1) rest' later table1 (by omega) (by omega) (by omega) ok
    · exact ih it' m v x n rest' later table few less (by omega) ok

/-- The answers that an equation lifts are stored. -/
private theorem demands_runs (c : Cells g y r) {rs : Slice signature.Read}
    (aimed : ∀ a ∈ rs.val, Aimed g y.equations.val.length a.target) (m : budget.Meter) :
    signature.rounds.Reading.demands r g rs m ⦃ o u => Later m u ∧ ∀ w, o = some w →
      (∀ a ∈ w.val, Shelved g a) ∧ (m.failure = none → u.failure = none) ⦄ := by
  obtain ⟨x,run,table,empty,_⟩ := Ownership.empty Unit
  unfold signature.rounds.Reading.demands
  simp only [run,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact demands_loop_runs c rs.val ⟨rs,0⟩ m (alloc.vec.Vec.new _) x 0 (rest_start rs) aimed table
    (by simp [empty]) (by simp) (by simp) (by simp)

/-- A sum that may stop at the end of the counter has at least its first part. -/
private theorem sum_least (a b : Usize) : a.val ≤ (core.num.Usize.saturating_add a b).val := by
  have := Nat.le_sub_one_of_lt a.hBounds
  rw [Structural.saturated]
  simp only [Usize.max,Usize.numBits]
  omega

/-- One equation returns, and an answer has been paid for. -/
private theorem equation_runs (compose : Composing) (ok : Live g s f t R y M N P m r)
    (low : k.val < y.equations.val.length) :
    signature.rounds.Reading.equation r g s y k m ⦃ o h u => Solved M N P y g m h r u ∧
      ∀ a, o = some a → Shelved h a ∧ u.failure = none ∧ spare u < spare m ⦄ := by
  unfold signature.rounds.Reading.equation
  step with equation_fit ok.fits low as ⟨e,read,_,_,reads⟩
  simp only [lift,bind_ok]
  step with charge_runs m (n := core.num.Usize.saturating_add (alloc.vec.Vec.len e.reads) 1#usize)
    (by rw [SourceReachedSettlement.Agreed.one_more]; have := RustM2.room; omega) as ⟨b,m1,later1,paid⟩
  split
  · rename_i yes
    obtain ⟨clean1,less⟩ := paid yes
    step with demands_runs ok.cells (rs := alloc.vec.Vec.deref e.reads)
      (by simpa using fun a mem => (reads a mem).2.2) m1 as ⟨o,m2,later2,lifted⟩
    cases o with
    | none => exact returns rfl ⟨ok.stays (later1.trans later2) ok.cells,by simp⟩
    | some v =>
      obtain ⟨stored,clean2⟩ := lifted v rfl
      have cap2 := cap_later ok.cap (later1.trans later2)
      have few := cap2.1 (clean2 clean1)
      dsimp only
      step with compose g s f t R y M N P e (alloc.vec.Vec.deref v) ok.world ok.fits ok.shelf ok.room
        (by omega) (List.mem_of_getElem? read) (by simpa using fun a mem => (stored a mem).2)
        as ⟨a,h,adds,shelf,here,double⟩
      step with items_low here.2 as ⟨xs,_⟩
      have grown := adds.count
      have delta := RustM3.sub_val (alloc.vec.Vec.len h.patterns) (alloc.vec.Vec.len g.patterns)
      have least := sum_least (core.num.Usize.saturating_sub (alloc.vec.Vec.len h.patterns)
        (alloc.vec.Vec.len g.patterns)) (Slice.len xs)
      simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at delta
      step with allocate_runs m2 _ as ⟨b1,m3,later3,paid3,_⟩
      have later := later1.trans (later2.trans later3)
      have cells := ok.cells.adds adds
      split
      · rename_i yes3
        obtain ⟨clean3,sum,most⟩ := paid3 yes3
        have cap3 : Cap P h m3 := by
          refine ⟨fun _ => ?_,by omega⟩
          rw [later3.max_storage]
          omega
        refine returns rfl ⟨⟨adds,later,shelf,cap3,cells⟩,?_⟩
        intro x eq
        cases eq
        exact ⟨here,clean3,lt_of_le_of_lt (spare_le (later2.trans later3)) less⟩
      · rename_i no
        have failed : m3.failure ≠ none := by
          apply ‹b1 = false → m3.failure ≠ none›
          simpa using no
        exact returns rfl ⟨⟨adds,later,shelf,⟨fun clean => absurd clean failed,by omega⟩,cells⟩,by simp⟩
  · exact returns rfl ⟨ok.stays later1 ok.cells,by simp⟩

private theorem step_loop_runs (compose : Composing) : ∀ (xs : List Key) (it : Iter Key) (g : graph.Graph)
    (m : budget.Meter) (v : alloc.vec.Vec (Option signature.Answer)), Rest it xs →
    Live g s f t R y M N P m r → (∀ k ∈ xs, k.val < y.equations.val.length) →
    v.val.length + xs.length ≤ Usize.max → Stocked g v.val →
    signature.rounds.Reading.step_loop it r.consulted r.classes r.cells r.unassigned r.waiting r.rounds
      r.classifications g s y m v ⦃ w h u => Solved M N P y g m h r u ∧ Stocked h w.val ∧
        (w.val.length = v.val.length + xs.length → xs ≠ [] → spare u < spare m) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it g m v rest ok low room stocked
    rw [signature.rounds.Reading.step_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ok.stays (.refl m) ok.cells,stocked,fun _ bad => absurd rfl bad⟩
  | cons k xs ih =>
    intro it g m v rest ok low room stocked
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room
    rw [signature.rounds.Reading.step_loop.eq_def,next,bind_ok]
    step with equation_runs compose ok (low k (by simp)) as ⟨o,g1,m1,solved,paid⟩
    cases o with
    | none =>
      refine returns rfl ⟨solved,by intro a mem; simp at mem,fun bad => ?_⟩
      simp at bad
    | some a =>
      obtain ⟨here,_,less⟩ := paid a rfl
      obtain ⟨w,push,grown⟩ := RustM2.push v (some a) (by omega)
      simp only [Option.isNone_some,Bool.false_eq_true,ite_false,push,bind_ok]
      refine WP.spec_mono (ih it' g1 m1 w rest' (ok.next solved) (fun k h => low k (by simp [h]))
        (by rw [grown]; simp; omega)
        (by rw [grown]; exact (stocked.adds solved.adds).more fun b eq => by cases eq; exact here)) ?_
      rintro ⟨z,h,u⟩ ⟨solved',stocked',_⟩
      exact ⟨solved.trans solved',stocked',fun _ _ => lt_of_le_of_lt (spare_le solved'.later) less⟩

/-- One round over a group. A complete one spends work. -/
private theorem round_runs (compose : Composing) (ok : Live g s f t R y M N P m r)
    (all : ∀ k ∈ ks.val, k.val < y.equations.val.length) :
    signature.rounds.Reading.step r g s y ks m ⦃ v q h u => Solved M N P y g m h q u ∧ Stocked h v.val ∧
      (v.val.length = ks.val.length → ks.val ≠ [] → spare u < spare m) ⦄ := by
  unfold signature.rounds.Reading.step
  simp only [lift,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  have cells : Cells g y {r with rounds := core.num.Usize.saturating_add r.rounds 1#usize} :=
    ⟨ok.cells.classes,ok.cells.cells,ok.cells.unassigned,ok.cells.waiting,ok.cells.stored⟩
  refine via _ (step_loop_runs (r := {r with rounds := core.num.Usize.saturating_add r.rounds 1#usize})
    compose ks.val ⟨ks,0⟩ g m (alloc.vec.Vec.new _) (rest_start ks)
    ⟨ok.world,ok.fits,ok.room,ok.shelf,ok.cap,cells⟩ all (by simp) (by intro a mem; simp at mem)) ?_
  rintro ⟨v,h,u⟩ ⟨solved,stocked,less⟩
  exact returns rfl ⟨solved,stocked,fun size => less (by simpa using size)⟩

private theorem equal_loop_runs (compare : Comparing) (shelf : Shelf g M N) (walk : M < Usize.max)
    (c : Cells g y r) {vs : Slice (Option signature.Answer)} (stocked : Stocked g vs.val) :
    ∀ (xs : List Key) (it : Cursor Key), Rest it.iter xs → it.count.val + xs.length ≤ Usize.max →
      (∀ k ∈ xs, k.val < y.equations.val.length) →
      signature.rounds.Reading.equal_loop it r g vs ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it rest count low
    rw [signature.rounds.Reading.equal_loop.eq_def,last rest,bind_ok]
    exact returns rfl trivial
  | cons k xs ih =>
    intro it rest count low
    obtain ⟨it',next,rest',step⟩ := advance rest count
    simp only [List.length_cons] at count
    rw [signature.rounds.Reading.equal_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,fetch,bind_ok]
    cases read : vs.val[it.count.val]? with
    | none => exact returns rfl trivial
    | some o =>
      cases o with
      | none => exact returns rfl trivial
      | some a =>
        dsimp only
        step with reading_get_runs c (low k (by simp)) as ⟨o,known⟩
        cases o with
        | none => exact returns rfl trivial
        | some b =>
          dsimp only
          step with compare g M N a b shelf walk (stocked a (List.mem_of_getElem? read)).2 (known b rfl).2
            as ⟨same⟩
          split
          · exact ih it' rest' (by omega) fun k h => low k (by simp [h])
          · exact returns rfl trivial

/-- A round can be compared with the tables. -/
private theorem equal_runs (compare : Comparing) (shelf : Shelf g M N) (walk : M < Usize.max) (c : Cells g y r)
    (all : ∀ k ∈ ks.val, k.val < y.equations.val.length) {vs : Slice (Option signature.Answer)}
    (stocked : Stocked g vs.val) : signature.rounds.Reading.equal r g ks vs ⦃ _ => True ⦄ := by
  unfold signature.rounds.Reading.equal
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  exact equal_loop_runs compare shelf walk c stocked ks.val ⟨⟨ks,0⟩,0#usize⟩ (rest_start ks) (by simp) all

private theorem lifts_loop_runs (c : Cells g y r) : ∀ (xs : List Key) (it : Iter Key), Rest it xs →
    (∀ k ∈ xs, k.val < y.equations.val.length) →
    signature.rounds.Reading.lifts_loop it r ⦃ b => b = true → xs ≠ [] ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it rest low
    rw [signature.rounds.Reading.lifts_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl (by simp)
  | cons k xs ih =>
    intro it rest low
    obtain ⟨it',next,rest'⟩ := more rest
    rw [signature.rounds.Reading.lifts_loop.eq_def,next,bind_ok]
    step with reading_get_runs c (low k (by simp)) as ⟨o,_⟩
    refine via (fun p => p.1 = it') ?_ ?_
    · cases o with
      | none => exact returns rfl rfl
      | some a =>
        dsimp only
        split <;> (rw [bind_ok]; exact returns rfl rfl)
    · rintro ⟨it1,b⟩ eq
      dsimp only at eq
      subst eq
      simp only [uncurry_apply_pair]
      split
      · exact returns rfl fun _ => by simp
      · exact WP.spec_mono (ih it1 rest' fun k h => low k (by simp [h])) fun _ _ _ => by simp

/-- An answer that asks for arguments belongs to some key. -/
private theorem lifts_runs (c : Cells g y r) (all : ∀ k ∈ ks.val, k.val < y.equations.val.length) :
    signature.rounds.Reading.lifts r ks ⦃ b => b = true → ks.val ≠ [] ⦄ := by
  unfold signature.rounds.Reading.lifts
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact lifts_loop_runs c ks.val ⟨ks,0⟩ (rest_start ks) all

private theorem settle_loop_runs (compose : Composing) (compare : Comparing)
    (all : ∀ k ∈ ks.val, k.val < y.equations.val.length) (some : ks.val ≠ []) : ∀ (n : Nat) (g : graph.Graph)
      (m : budget.Meter) (r : signature.rounds.Reading) (saved : alloc.vec.Vec (Option signature.Answer))
      (age width : Usize), spare m = n → Live g s f t R y M N P m r → Stocked g saved.val →
      signature.rounds.Reading.settle_loop r g s y ks m saved age width
        ⦃ q h u => Solved M N P y g m h q u ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g m r saved age width size ok stocked
    have none : ∀ (h : graph.Graph) (a : signature.Answer), Option.none = Option.some a → Shelved h a := by simp
    rw [signature.rounds.Reading.settle_loop.eq_def]
    step with round_runs compose ok all as ⟨v,r1,g1,m1,solved,new,less⟩
    have ok1 := ok.next solved
    have walk := ok.room.walk
    split
    · step with reset_runs solved.cells ks (none g1) as ⟨r2,c2⟩
      exact solved.trans (ok1.stays (.refl m1) c2)
    · rename_i even
      have full : v.val.length = ks.val.length := by simpa using even
      have new' : Stocked g1 (alloc.vec.Vec.deref v).val := by simpa using new
      step with equal_runs compare solved.shelf walk solved.cells all new' as ⟨b⟩
      split
      · step with install_runs solved.cells ks new' as ⟨r2,c2⟩
        exact solved.trans (ok1.stays (.refl m1) c2)
      · step with install_runs solved.cells ks new' as ⟨r2,c2⟩
        have next := solved.trans (ok1.stays (.refl m1) c2)
        have ok2 := ok.next next
        step with equal_runs compare solved.shelf walk c2 all
          (vs := alloc.vec.Vec.deref saved) (by simpa using stocked.adds solved.adds) as ⟨b1⟩
        split
        · step with reset_runs c2 ks (none g1) as ⟨r3,c3⟩
          exact solved.trans (ok1.stays (.refl m1) c3)
        · simp only [lift,bind_ok]
          split
          · exact WP.spec_mono (ih (spare m1) (size ▸ less full some) g1 m1 r2 v _ _ rfl ok2 new)
              fun _ h => next.trans h
          · exact WP.spec_mono (ih (spare m1) (size ▸ less full some) g1 m1 r2 saved _ _ rfl ok2
              (stocked.adds solved.adds)) fun _ h => next.trans h

/-- The rounds of a group with a key come to an end. -/
private theorem settle_runs (compose : Composing) (compare : Comparing) (ok : Live g s f t R y M N P m r)
    (all : ∀ k ∈ ks.val, k.val < y.equations.val.length) (some : ks.val ≠ []) :
    signature.rounds.Reading.settle r g s y ks m ⦃ q h u => Solved M N P y g m h q u ⦄ := by
  unfold signature.rounds.Reading.settle
  step with reading_snapshot_runs ok.cells all as ⟨v,_,stocked⟩
  exact settle_loop_runs compose compare all some _ g m r v _ _ rfl ok stocked

/-- A graph with a list has the list that every group starts from. -/
theorem component_runs (compose : Composing) (compare : Comparing) (ok : Live g s f t R y M N P m r)
    (all : ∀ k ∈ ks.val, k.val < y.equations.val.length) (first : 0 < g.patterns.val.length)
    (recursive : Bool) :
    signature.rounds.Reading.component r g s y ks recursive m ⦃ q h u => Solved M N P y g m h q u ⦄ := by
  unfold signature.rounds.Reading.component
  step with answer_runs (g := g) (ps := 0#usize) (by simpa using first) as ⟨closed,here⟩
  step with reset_runs ok.cells ks (o := some closed) (fun a eq => by cases eq; exact here) as ⟨r1,c1⟩
  have first1 := ok.stays (.refl m) c1
  step with round_runs compose (ok.next first1) all as ⟨v,r2,g2,m2,solved,new,_⟩
  have next := first1.trans solved
  have ok2 := ok.next next
  split
  · step with reset_runs solved.cells ks (o := none) (by simp) as ⟨r3,c3⟩
    exact next.trans (ok2.stays (.refl m2) c3)
  · step with install_runs solved.cells ks (vs := alloc.vec.Vec.deref v) (by simpa using new) as ⟨r3,c3⟩
    have done := next.trans (ok2.stays (.refl m2) c3)
    split
    · step with lifts_runs c3 all as ⟨b,some⟩
      split
      · rename_i yes
        exact WP.spec_mono (settle_runs compose compare (ok.next done) all (some yes)) fun _ h => done.trans h
      · exact returns rfl done
    · exact returns rfl done

end RustM4.Configured.SourceRounds
