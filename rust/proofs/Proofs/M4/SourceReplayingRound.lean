import Proofs.M4.SourceReplayingLook

/-! One round over the members of a group. Each list is charged when it is made, so a clean
meter bounds the lists, and the work that is paid bounds the table entries. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceScheduledRewriting (Titled)

/-- Every walk through the stored list `l` meets at most `B` entries. -/
def Brief (g : graph.Graph) (B : Nat) (l : graph.Patterns) : Prop :=
  ∀ v xs, g.patterns.val[l.val]? = some v → Patterns.Expansion g v.val xs → xs.length ≤ B

/-- The fixed numbers of a replay. `P` bounds the lists of a clean state together with the storage
that is left, `E` bounds the table entries, and `B` bounds the walk through an answer. -/
structure Scale (g : graph.Graph) (y : signature.System) (L M N H P E B : Nat) : Prop where
  own : ∀ e ∈ y.equations.val, ∃ o : alloc.vec.Vec graph.Pattern,
    g.patterns.val[e.own.val]? = some o ∧ Bare o.val ∧ o.val.length ≤ L
  walk : L + 2 * H + N + (4 * (P + g.bodies.val.length) + 10) ≤ M
  wide : 4 * M + 4 ≤ Usize.max
  table : E < Usize.max
  reads : 4 * reads y + 1 ≤ Usize.max
  few : 2 * y.equations.val.length ≤ Usize.max
  first : 0 < g.patterns.val.length
  shelf : Shelf g M N
  old : ∀ l : graph.Patterns, l.val < g.patterns.val.length → Brief g B l
  brief : H + N + P ≤ B

/-- A replay between two of its steps. `z` more lists and `e` more table entries are free. -/
structure Standing (o : graph.Graph) (y : signature.System) (cs : alloc.vec.Vec Bool) (M N H P E B : Nat) (ns : List Nat)
    (p : signature.replay.Replay) (g : graph.Graph) (m : budget.Meter) (z e : Nat) : Prop where
  adds : Adds o g
  home : Worded g M N ns
  cells : Celled g y p
  classes : p.classes = cs
  lists : g.patterns.val.length ≤ 4 * (P + g.bodies.val.length) + 10
  clean : m.failure = none → g.patterns.val.length + (m.max_storage.val - m.storage.val) + z ≤ P
  tables : ∃ K n, H ≤ K ∧ Listing g N K (fun _ => False) p.lists n ∧ (m.failure = none → K = H) ∧
    n + 7 * (m.max_work.val - m.work.val) + e ≤ E
  limit : m.max_storage.val ≤ H
  neat : m.failure = none → ∀ a ∈ p.cells.val, Brief g B a.patterns

/-- The tables know every callee of the body `k`. -/
def Ready (t : overlay.Map) (g : graph.Graph) (y : signature.System) (cs : alloc.vec.Vec Bool) (V : catalog.Key → Prop)
    (k : signature.Key) : Prop :=
  ∀ x, y.equations.val[k.val]? = some x → Firsts (Active cs) (Known t g y V) (fun _ => False) x.reads.val

variable {o g h a b : graph.Graph} {L M N H P E n c d B z e : Nat} {ns : List Nat} {S V W : catalog.Key → Prop} {l : graph.Patterns}
  {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop} {cs : alloc.vec.Vec Bool}
  {p q : signature.replay.Replay} {y : signature.System} {m u : budget.Meter} {k : signature.Key}

theorem Brief.adds (e : Brief g B l) (here : l.val < g.patterns.val.length) (shelf : Shelf g M N) (a : Adds g h) :
    Brief h B l := by
  intro v xs read walk
  have old := List.getElem?_eq_getElem here
  cases Option.some.inj ((a.kept old).symm.trans read)
  exact e _ xs old (a.same shelf old walk)

theorem Joint.brief (j : Joint g N H l) (small : H + N + g.patterns.val.length ≤ B) : Brief g B l :=
  fun v xs read walk => (j.walk v xs read walk).2.trans small

theorem Ready.later (r : Ready t g y cs V k) (titled : Titled t g) (adds : Adds g h) (sub : ∀ k, V k → W k) :
    Ready t h y cs W k := fun x read => (r x read).mono fun _ known => known.later titled adds sub

theorem Standing.later (e' : Standing o y cs M N H P E B ns p g m z e) (more : Later m u) :
    Standing o y cs M N H P E B ns p g u z e := by
  obtain ⟨K,n,wide,list,clean,few⟩ := e'.tables
  have := more.storage
  have := more.work
  refine ⟨e'.adds,e'.home,e'.cells,e'.classes,e'.lists,fun clear => ?_,⟨K,n,wide,list,fun clear => clean (more.clean clear),?_⟩,?_,fun clear => e'.neat (more.clean clear)⟩
  · have := e'.clean (more.clean clear)
    rw [more.max_storage]
    omega
  · rw [more.max_work]
    omega
  · rw [more.max_storage]
    exact e'.limit

theorem reads_low {x : signature.Equation} (mem : x ∈ y.equations.val) : x.reads.val.length ≤ reads y :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : signature.Equation => e.reads.val.length) mem)

/-- What a part of a replay keeps. Only the lists, the answers, the directory and the cycles change. -/
structure Went (t : overlay.Map) (y : signature.System) (cs : alloc.vec.Vec Bool) (p : signature.replay.Replay)
    (g : graph.Graph) (m : budget.Meter) (q : signature.replay.Replay) (h : graph.Graph) (u : budget.Meter) : Prop where
  adds : Adds g h
  later : Later m u
  first : q.first = p.first
  cycles : q.cycles = p.cycles
  views : ∀ k, Has p.lists.views k → Has q.lists.views k

theorem Went.refl (t y cs) (p : signature.replay.Replay) (g : graph.Graph) (m : budget.Meter) : Went t y cs p g m p g m :=
  ⟨.refl g,.refl m,rfl,rfl,fun _ h => h⟩

theorem Went.trans {r : signature.replay.Replay} {i : graph.Graph} {v : budget.Meter} (one : Went t y cs p g m q h u)
    (two : Went t y cs q h u r i v) : Went t y cs p g m r i v :=
  ⟨one.adds.trans two.adds,one.later.trans two.later,two.first.trans one.first,two.cycles.trans one.cycles,
    fun k e => two.views k (one.views k e)⟩

theorem step_loop (world : World o s f t R) (titled : Titled t o) (fit : Fit o y) (scale : Scale o y L M N H P E B) :
    ∀ (ks : List signature.Key) (it : core.slice.iter.Iter signature.Key) (p : signature.replay.Replay) (g : graph.Graph)
      (m : budget.Meter) (next : alloc.vec.Vec signature.Answer), Rest it ks →
      (∀ k ∈ ks, k.val < y.equations.val.length) → Standing o y cs M N H P E B ns p g m z e →
      (∀ a ∈ next.val, Shelved g a) → (m.failure = none → ∀ a ∈ next.val, Joint g N H a.patterns) →
      next.val.length + ks.length ≤ Usize.max →
      katlang_kernel.signature.replay.Replay.step_loop it p g s t y m next ⦃ out q h u =>
        Standing o y cs M N H P E B ns q h u z e ∧ Went t y cs p g m q h u ∧ (∀ a ∈ out.val, Shelved h a) ∧
        out.val.length ≤ next.val.length + ks.length ∧
        (u.failure = none → (∀ a ∈ out.val, Joint h N H a.patterns) ∧ out.val.length = next.val.length + ks.length ∧
          (∀ k ∈ ks, Ready t h y cs (Has q.lists.views) k) ∧
          (ks ≠ [] → u.max_work.val - u.work.val < m.max_work.val - m.work.val)) ⦄ := by
  have far := RustM3.spaceForSource
  have := scale.walk
  have := scale.wide
  have := scale.table
  have := scale.reads
  intro ks
  induction ks with
  | nil =>
    intro it p g m next rest _ stand good joint _
    rw [katlang_kernel.signature.replay.Replay.step_loop.eq_def,exhausted rest,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨stand,.refl ..,good,by simp,fun clear => ⟨joint clear,by simp,by simp,fun no => absurd rfl no⟩⟩
  | cons k ks ih =>
    intro it p g m next rest low stand good joint room
    simp only [List.length_cons] at room
    obtain ⟨j,turn,rest'⟩ := RustM2.more rest
    rw [katlang_kernel.signature.replay.Replay.step_loop.eq_def,turn,bind_ok]
    simp only [uncurry_apply_pair]
    have fits := fit.adds stand.adds
    have lowK := low k List.mem_cons_self
    obtain ⟨x,run,read,owner,_,reads⟩ := finishes (equation_fit fits lowK)
    have mem := List.mem_of_getElem? read
    have few := reads_low mem
    have bodies : g.bodies.val.length = o.bodies.val.length := by rw [stand.adds.program]
    have len : (alloc.vec.Vec.len x.reads).val = x.reads.val.length := by simp
    have size : (core.num.Usize.saturating_add (alloc.vec.Vec.len x.reads) 1#usize).val = x.reads.val.length + 1 := by
      have one : (1#usize).val = 1 := rfl
      rw [RustM3.add_val _ _ (by rw [len,one]; omega),len,one]
    rw [run,bind_ok]
    simp only [lift,bind_ok]
    step with spend_runs as ⟨b,m1,later1,paid,failed⟩
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      have stuck := failed rfl
      refine WP.spec_mono (ih j p g m1 next rest' (fun k mem => low k (List.mem_cons_of_mem _ mem)) (stand.later later1) good
        (fun clear => joint (later1.clean clear)) (by omega)) ?_
      rintro ⟨out,q,h,u⟩ ⟨stand',went,good',few',known⟩
      refine ⟨stand',(Went.mk (.refl g) later1 rfl rfl fun _ h => h : Went t y cs p g m p g m1).trans went,good',
        by simp only [List.length_cons]; omega,fun clear => absurd (went.later.clean clear) stuck⟩
    simp only [ite_true]
    obtain ⟨clear,work,most⟩ := paid rfl
    rw [size] at work most
    have most := most (by omega)
    have clear0 := later1.clean clear
    obtain ⟨K,n,_,list,same,entries⟩ := stand.tables
    cases same clear0
    have cap := stand.clean clear0
    have limit := stand.limit
    have world1 := world.adds stand.adds
    have titled1 := titled_more titled stand.adds
    refine WP.spec_bind (lifts_runs (S := Has p.lists.views) (m := m1) fits titled1 stand.home (list.know fun _ h => h)
      stand.cells read (by omega) (by omega)) ?_
    rintro ⟨ls,p1,a,m2⟩ ⟨looked,frame,lifted,few1,later2,firsts,views1⟩
    simp only [uncurry_apply_pair] at looked frame lifted few1 later2 firsts views1 ⊢
    have lists1 := looked.lists
    have adds1 := stand.adds.trans looked.adds
    obtain ⟨own,at',bare,short⟩ := scale.own x mem
    have bodies1 : a.bodies.val.length = o.bodies.val.length := by rw [adds1.program]
    have d : (alloc.vec.Vec.deref ls).val = ls.val := Slice.from_val _ _
    refine WP.spec_bind (complete_runs (S := Has p1.lists.views) (L := L) (world.adds adds1) looked.home
      (looked.tables.know fun _ h => h) (by rw [bodies1,← bodies]; exact owner) (adds1.kept at') bare short (by omega) (by omega)
      (by omega) (alloc.vec.Vec.deref ls) (by rw [d]; exact fun z hit => (lifted z hit).1) (by rw [d]; omega)
      (by rw [later2.max_storage,later1.max_storage]; exact limit)) ?_
    rintro ⟨w,x1,b,m3⟩ ⟨adds2,home2,lists2,stored,later3,K,wide,tables2,joint2,clean2⟩
    simp only [uncurry_apply_pair] at adds2 home2 lists2 stored later3 wide tables2 joint2 clean2 ⊢
    have adds3 := adds1.trans adds2
    have bodies2 : b.bodies.val.length = o.bodies.val.length := by rw [adds3.program]
    have grown := (looked.adds.trans adds2).count
    obtain ⟨next1,push,eq⟩ := RustM2.push next w (by omega)
    rw [push,bind_ok]
    have diff : (core.num.Usize.saturating_sub (alloc.vec.Vec.len b.patterns) (alloc.vec.Vec.len g.patterns)).val =
        b.patterns.val.length - g.patterns.val.length := by rw [RustM3.sub_val]; simp
    step with allocate_runs as ⟨b1,m4,later4,paid4,failed4⟩
    have all := later1.trans (later2.trans (later3.trans later4))
    have storage := (later1.trans (later2.trans later3)).storage
    have worked := (later2.trans (later3.trans later4)).work
    have stand' : Standing o y cs M N H P E B ns {p1 with lists := x1} b m4 z e := by
      refine ⟨adds3,home2,⟨by show p1.cells.val.length = _; rw [frame]; exact stand.cells.count,fun v hit => ?_⟩,
        by show p1.classes = cs; rw [frame]; exact stand.classes,by rw [bodies2,← bodies]; omega,fun clear4 => ?_,
        ⟨K,_,wide,tables2.know fun _ no => no.elim,fun clear4 => clean2 (later4.clean clear4),?_⟩,
        by rw [all.max_storage]; exact limit,fun _ v hit => ?_⟩
      · have hit : v ∈ p1.cells.val := hit
        rw [frame] at hit
        exact ((stand.cells.stored v hit).adds looked.adds).adds adds2
      · have yes : b1 = true := by
          cases b1
          · exact absurd clear4 (failed4 rfl)
          · rfl
        obtain ⟨_,sum,fits'⟩ := paid4 yes
        rw [diff] at sum fits'
        rw [(later1.trans (later2.trans later3)).max_storage] at fits'
        rw [all.max_storage]
        by_cases none' : b.patterns.val.length - g.patterns.val.length = 0
        · omega
        · have := fits' none'
          omega
      · rw [all.max_work]
        omega
      · have hit : v ∈ p1.cells.val := hit
        rw [frame] at hit
        exact (stand.neat clear0 v hit).adds (stand.cells.stored v hit).2 stand.home.shelf (looked.adds.trans adds2)
    refine WP.spec_mono (ih j {p1 with lists := x1} b m4 next1 rest' (fun k mem => low k (List.mem_cons_of_mem _ mem)) stand'
      (fun v hit => ?_) (fun clear4 v hit => ?_) (by rw [eq]; simp; omega)) ?_
    · rw [eq,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact ((good v old).adds looked.adds).adds adds2
      · exact stored
    · rw [eq,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact (joint clear0 v old).adds stand.home.shelf (looked.adds.trans adds2)
      · rw [← clean2 (later4.clean clear4)]
        exact joint2
    rintro ⟨out,q,h,u⟩ ⟨last,went,good',few',known⟩
    have views2 := tables2.views.2
    have here : Went t y cs p g m {p1 with lists := x1} b m4 :=
      ⟨looked.adds.trans adds2,all,by show p1.first = _; rw [frame],by show p1.cycles = _; rw [frame],
        fun k hit => views2 k (views1 k hit)⟩
    refine ⟨last,here.trans went,good',by rw [eq] at few'; simp only [List.length_append,List.length_singleton] at few'; simp only [List.length_cons]; omega,
      fun clear' => ?_⟩
    obtain ⟨joints,total,ready,_⟩ := known clear'
    refine ⟨joints,by rw [total,eq]; simp; omega,fun k' hit => ?_,fun _ => ?_⟩
    · rcases List.mem_cons.mp hit with rfl | hit
      · intro x' read'
        cases Option.some.inj (read.symm.trans read')
        have on : p.classes = cs := stand.classes
        rw [on] at firsts
        exact firsts.mono fun _ seen => seen.later (titled_more titled adds1) (adds2.trans went.adds)
          fun k hit => went.views k (views2 k hit)
      · exact ready k' hit
    · have := went.later.work
      rw [(all.trans went.later).max_work]
      omega

end RustM4.Configured.SourceReplaying
