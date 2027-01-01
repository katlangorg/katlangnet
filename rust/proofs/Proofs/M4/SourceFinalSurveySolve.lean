import Proofs.M4.SourceFinalSurveyObserve

/-! Address bounds between successive successful rounds of the solver.
Keep the size of the inputs in each layer. The extra estimates used for
the termination of agreement are unnecessary on this route. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas Aeneas.Std Result katlang_kernel Ownership Access.Root
open SourceScheduledSettlement SourceReachedSettlement SourceReachedSettlement.Agreed
open katlang_kernel.«structure».solve

variable {g : graph.Graph} {z s : scope.Scopes} {n : Nat} {q : Queue} {l : Layers}
  {f : «structure».Facts} {m : budget.Meter}

private structure Round (g : graph.Graph) (z : scope.Scopes) (n : Nat) (q : Queue)
    (s : scope.Scopes) (l : Layers) (f : «structure».Facts) (m : budget.Meter) : Prop where
  steady : Steady g z n q s l f m
  room : Schedule.Room q m
  raw : Still.Brief z l.raw
  lower : Still.Brief z l.lower
  formation : Still.Brief z f

private theorem brief {v : «structure».Facts} (h : Still.Brief z v) : Still.Same z v.absent v := ⟨rfl,h⟩

private theorem Round.passes (h : Round g z n q s l f m) (seats : Seated g z) :
    ∃ u e w, Passes g s l f q u e w ∧ Round g z n w s u e m := by
  obtain ⟨u,e,w,calls,state,room,_⟩ := h.steady.passes seats h.room
  have seen := calls
  obtain ⟨a1,q1,e1,a2,q2,e2,b1,q3,e3,b2,q4,e4,c1,q5,e5,q6,e6,q7,e7,e8⟩ := seen
  exact ⟨u,e,w,calls,state,room,
    (Still.cycled (Still.cycled (Still.cycled (brief h.raw) e1) e2) e7).2,
    (Still.cycled (Still.cycled (Still.cycled (brief h.lower) e3) e4) e8).2,
    (Still.cycled (Still.cycled (brief h.formation) e5) e6).2⟩

/-- The six passes over receivers keep the state as well. -/
private theorem Round.receivers (h : Round g z n q s l f m) (seats : Seated g z) :
    ∃ u e w, SourceScheduledSettlement.Receivers g s l f q u e w ∧ Round g z n w s u e m := by
  obtain ⟨u,e,w,calls,state,room,_⟩ := h.steady.receivers seats h.room
  have seen := calls
  obtain ⟨a1,q1,e1,b1,q2,e2,c1,q3,e3,q4,e4,q5,e5,e6⟩ := seen
  exact ⟨u,e,w,calls,state,room,(Still.cycled (Still.cycled (brief h.raw) e1) e4).2,
    (Still.cycled (Still.cycled (brief h.lower) e2) e5).2,
    (Still.cycled (Still.cycled (brief h.formation) e3) e6).2⟩

private theorem Round.marked (h : Round g z n q s l f m) :
    ∃ u e w, Layers.keep_markers l g s f q = .ok (u,e,w) ∧ Round g z n w s u e m := by
  obtain ⟨u,e,w,run,state,room,_⟩ := h.steady.keep_markers h.room
  obtain ⟨raw,lower,formation⟩ :=
    Still.marked ⟨(brief h.raw),(brief h.lower),(brief h.formation)⟩ run
  exact ⟨u,e,w,run,state,room,raw.2,lower.2,formation.2⟩

/-- A whole run of the queue and the charge of the round keep its state. -/
private theorem Round.drained (h : Round g z n q s l f m) (sized : Sized g z n) (count : Usize) :
    ∃ x t v e c y b, Queue.process q g s l f m = .ok (x,t,v,e,c) ∧
      budget.Meter.spend c count = .ok (y,b) ∧ (y = false → b.failure ≠ none) ∧
      (y = true → Round g z n x t v e b) := by
  obtain ⟨x,t,v,e,c,run,cap,work,keep⟩ := drain_runs sized h.steady h.room
  obtain ⟨⟨y,b⟩,pay,more,paid,dead⟩ := finishes (spend_runs c count)
  refine ⟨x,t,v,e,c,y,b,run,pay,dead,?_⟩
  rintro rfl
  obtain ⟨clean,total,room⟩ := paid rfl
  have before := more.clean clean
  obtain ⟨w,⟨steady,places⟩,next,_⟩ := keep before
  obtain ⟨state,places⟩ := steady.emptied places next
  obtain ⟨state,places,_⟩ := state.paid places pay
  obtain ⟨⟨_,raw,lower,formation⟩,calm⟩ :=
    Still.processed ⟨fun i => by rw [span,span,h.steady.same],(brief h.raw),(brief h.lower),
      (brief h.formation)⟩ run
  exact ⟨state,places,raw.2,lower.2,formation.2⟩

/-- A pass that offers every ordered body again keeps the state of a round. -/
private theorem Round.again (h : Round g z n q s l f m)
    (go : core.slice.iter.Iter graph.Instance → Queue → Result Queue)
    (same : go = (fun it q => run_loop0_loop0 it s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads q) ∨
      go = (fun it q => run_loop0_loop1 it s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads q) ∨
      go = (fun it q => run_loop0_loop2 it s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads q)) :
    ∃ w, go ⟨alloc.vec.Vec.deref s.order,0⟩ q = .ok w ∧ Round g z n w s l f m := by
  obtain ⟨w,run,state,room,_⟩ := h.steady.reschedule h.room go same
  exact ⟨w,run,state,room,h.raw,h.lower,h.formation⟩

private theorem layer {x y : «structure».Facts} {r b o} (h : Layered g m x)
    (call : «structure».agreement.observe g s x m o = .ok (b,y,r)) :
    Worked m r ∧ y.summaries = x.summaries ∧ Layered g r y := by
  obtain ⟨held,same,kept,more⟩ := observation_kept h.held call
  refine ⟨more,kept,held,?_,?_⟩
  · rw [same,more.storage]; exact h.answers
  · rw [same]; exact h.offered.trans more.work

private theorem later {x : «structure».Facts} {r} (h : Layered g m x) (more : Worked m r) :
    Layered g r x :=
  ⟨h.held,by rw [more.storage]; exact h.answers,h.offered.trans more.work⟩

private theorem Round.observed (h : Round g z n q s l f m) {b1 u1 t1 b2 u2 t2 b3 u3 t3}
    (one : «structure».agreement.observe g s l.raw m false = .ok (b1,u1,t1))
    (two : «structure».agreement.observe g s l.lower t1 false = .ok (b2,u2,t2))
    (three : «structure».agreement.observe g s f t2 true = .ok (b3,u3,t3)) :
    Round g z n q s ⟨u1,u2⟩ u3 t3 := by
  have st := h.steady
  obtain ⟨m1,raw,r⟩ := layer st.raw one
  obtain ⟨m2,low,w⟩ := layer (later st.lower m1) two
  obtain ⟨m3,here,e⟩ := layer (later st.formation (m1.trans m2)) three
  have more := m1.trans (m2.trans m3)
  have work := more.work
  refine ⟨{st with
    listeners := ⟨st.listeners.read,st.listeners.rows,st.listeners.keys,
      fun clean => by rw [more.storage]; exact st.listeners.paid (more.clean clean)⟩
    raw := later r (m2.trans m3), lower := later w m3, formation := e
    limit := by rw [more.limit]; exact st.limit
    stored := by rw [more.storage,more.limit]; exact st.stored
    chosen := by have := st.chosen; omega
    refused := by have := st.refused; omega},?_,?_,?_,?_⟩
  · have := h.room
    unfold Schedule.Room at *
    rw [more.cap]
    omega
  · exact fun i x hit => h.raw i x (by rw [← raw]; exact hit)
  · exact fun i x hit => h.lower i x (by rw [← low]; exact hit)
  · exact fun i x hit => h.formation i x (by rw [← here]; exact hit)

private theorem marks_runs (h : Round g z n q s l f m) (o : Bool) :
    (if o = true then do
        let (e,u,w) ← if core.option.Option.is_none m.failure = true then do
            let (u,e,w) ← Layers.keep_markers l g s f q
            ok (e,u,w)
          else ok (f,l,q)
        ok (e,u,m,w)
      else ok (f,l,m,q)) ⦃ fun r => Round g z n r.2.2.2 s r.2.1 r.1 r.2.2.1 ∧ r.2.2.1 = m ⦄ := by
  cases o with
  | false => exact returns rfl ⟨h,rfl⟩
  | true =>
    simp only [↓reduceIte]
    split
    · obtain ⟨u,e,w,run,state⟩ := h.marked
      simp only [run,bind_ok,uncurry_apply_pair]
      exact returns (x := (e,u,m,w)) rfl ⟨state,rfl⟩
    · simp only [bind_ok,uncurry_apply_pair]
      exact returns (x := (f,l,m,q)) rfl ⟨h,rfl⟩

private def Exit (g : graph.Graph) (z : scope.Scopes) (n : Nat)
    (p : scope.Scopes × «structure».Facts × Layers × budget.Meter) : Prop :=
  p.2.2.2.failure = none → ∃ q, Round g z n q p.1 p.2.2.1 p.2.1 p.2.2.2

set_option maxHeartbeats 1400000 in
private theorem solved (count : Usize) (sized : Sized g z n) (seats : Seated g z) :
    ∀ s f l m q, Round g z n q s l f m → Returns (Exit g z n) (run_loop0 g s f l m count q) := by
  apply run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s f l m q, Round g z n q s l f m → Returns (Exit g z n) (loop s f l m q))
  · frame_admissible
  intro loop ih s f l m q h p run
  dsimp only at run
  obtain ⟨x,t,v,e,c,y,b,drain,pay,dead,good⟩ := h.drained sized count
  rw [drain,bind_ok] at run
  cases y with
  | false =>
    simp only [uncurry_apply_pair,pay,bind_ok,Bool.false_eq_true,↓reduceIte] at run
    cases Result.ok_injective run
    exact fun clean => absurd clean (dead rfl)
  | true =>
  obtain ⟨u,e1,q1,calls,state⟩ := (good rfl).passes seats
  obtain ⟨a1,p1,c1,a2,p2,c2,b1,p3,c3,b2,p4,c4,d1,p5,c5,p6,c6,p7,c7,c8⟩ := calls
  simp only [uncurry_apply_pair,pay,bind_ok,↓reduceIte,c1,c2,c3,c4,c5,c6,c7,c8] at run
  obtain ⟨quiet,_,run⟩ := returned run
  obtain ⟨⟨e2,a2,b2,q2⟩,more,run⟩ := returned run
  have state : Round g z n q2 t ⟨a2,b2⟩ e2 b := by
    split at more
    · obtain ⟨u2,e2,q2,calls,next⟩ := state.receivers seats
      obtain ⟨a1,p1,c1,b1,p2,c2,d1,p3,c3,p4,c4,p5,c5,c6⟩ := calls
      simp only [uncurry_apply_pair,bind_ok,c1,c2,c3,c4,c5,c6] at more
      cases Result.ok_injective more
      exact next
    cases Result.ok_injective more
    exact state
  have leave : ∀ {q' l' f' b'}, Round g z n q' t l' f' b' →
      Returns (Exit g z n) (do
        let o ← alloc.vec.Vec.is_empty q'.entries
        if o = true then ok (t,f',l',b') else loop t f' l' b' q') := by
    intro q' l' f' b' h p run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact fun _ => ⟨_,h⟩
    exact ih _ _ _ _ _ h _ run
  have close : ∀ {q' l' f' b'}, Round g z n q' t l' f' b' → ∀ o : Bool,
      Returns (Exit g z n)
      (do let (e,u,b',w) ← if o = true then do
              let (e,u,w) ← if core.option.Option.is_none b'.failure = true then do
                  let (u,e,w) ← Layers.keep_markers l' g t f' q'
                  ok (e,u,w)
                else ok (f',l',q')
              ok (e,u,b',w)
            else ok (f',l',b',q')
          let o ← alloc.vec.Vec.is_empty w.entries
          if o = true then ok (t,e,u,b') else loop t e u b' w) := by
    intro q' l' f' b' h o p run
    obtain ⟨⟨_,_,_,_⟩,again,kept,_⟩ := finishes (marks_runs h o)
    rw [again,bind_ok] at run
    exact leave kept p run
  obtain ⟨still,_,run⟩ := returned run
  split at run
  swap
  · exact close state false _ run
  split at run
  swap
  · simp only [bind_ok,uncurry_apply_pair] at run
    exact leave state _ run
  obtain ⟨⟨_,_,_⟩,one,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,two,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,three,run⟩ := returned run
  have state := state.observed one two three
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨w,sent,next⟩ := state.again _ (.inl rfl)
    simp only [core.slice.Slice.iter,bind_ok,sent] at run
    obtain ⟨o,_,run⟩ := returned run
    exact close next o _ run
  split at run
  · obtain ⟨w,sent,next⟩ := state.again _ (.inr (.inl rfl))
    simp only [core.slice.Slice.iter,bind_ok,sent] at run
    obtain ⟨o,_,run⟩ := returned run
    exact close next o _ run
  split at run
  · obtain ⟨w,sent,next⟩ := state.again _ (.inr (.inr rfl))
    simp only [core.slice.Slice.iter,bind_ok,sent] at run
    obtain ⟨o,_,run⟩ := returned run
    exact close next o _ run
  exact close state true _ run

/-- All three layers pass through the same checks, including on 32-bit machines. -/
theorem solver_bounds (count : Usize) (sized : Sized g z n) (seats : Seated g z)
    (h : Ready g z n q s l f m) {u e k b} (call : run_loop0 g s f l m count q = .ok (u,e,k,b))
    (clean : b.failure = none) : (∃ w, Steady g z n w u k e b) ∧ Still.Brief z e := by
  obtain ⟨w,out⟩ := solved count sized seats s f l m q
    ⟨h.steady,h.room,h.raw.2,h.lower.2,h.formation.2⟩ _ call clean
  exact ⟨⟨w,out.steady⟩,out.formation⟩

end RustM4.Configured.SourceFinalSurvey
