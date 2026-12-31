import Proofs.M4.SourceReachedSettlementAgreement
import Proofs.M4.SourceReachedSettlementBlank

/-! One round of the structure solver, and the whole loop. A round runs the
queue, pays its charge and passes over the cycles. Agreement and the pass
over markers run behind their guards. A round that goes on has paid for
every ordered body, so the spare work falls and the loop ends. -/

namespace RustM4.Configured.SourceReachedSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement Agreed
open katlang_kernel.«structure».solve

variable {g : graph.Graph} {z s : scope.Scopes} {n : Nat} {q : Queue} {l : Layers}
  {f t : «structure».Facts} {m b : budget.Meter}

/-- The work that a meter can still grant, whether it failed or not. -/
def rest (m : budget.Meter) : Nat := m.max_work.val - m.work.val

/-- The spare work of a meter leaves room for the waits that nobody pays for. -/
structure Spare (g : graph.Graph) (z : scope.Scopes) (m : budget.Meter) : Prop where
  heads : ∀ i ∈ z.order.val, rest m + (targets g i + (302+2)) ≤ Usize.max
  order : rest m + 2*z.order.val.length ≤ Usize.max
  tight : rest m < Usize.max

theorem Spare.later (h : Spare g z m) (less : rest b ≤ rest m) : Spare g z b :=
  ⟨fun i hit => (Nat.add_le_add_right less _).trans (h.heads i hit),
    (Nat.add_le_add_right less _).trans h.order,less.trans_lt h.tight⟩

theorem Spare.slack (h : Spare g z m) : Slack g z 302 m := by
  have low : left m ≤ rest m := by
    unfold left rest
    cases m.failure with
    | none => exact le_rfl
    | some _ => exact Nat.zero_le _
  exact ⟨fun i hit => (Nat.add_le_add_right low _).trans (h.heads i hit),
    (Nat.add_le_add_right low _).trans h.order,low.trans_lt h.tight⟩

theorem Agreed.Worked.fewer (more : Worked m b) : rest b ≤ rest m := by
  have := more.work
  unfold rest
  rw [more.cap]
  omega

/-- Every excluded name of a layer has been paid for, and no summary keeps
more names than its level has reads. -/
def Neat (z : scope.Scopes) (m : budget.Meter) (f : «structure».Facts) : Prop :=
  Lacking m f ∧ Still.Brief z f

private theorem Neat.still (h : Neat z m f) : Still.Same z f.absent f := ⟨rfl,h.2⟩

private theorem Neat.same (h : Neat z m f) (next : Still.Same z f.absent t) : Neat z m t :=
  ⟨by unfold Lacking; rw [next.1]; exact h.1,next.2⟩

private theorem Neat.seen (h : Neat z m f) (same : t.summaries = f.summaries)
    (lacks : Lacking b t) : Neat z b t :=
  ⟨lacks,fun i x hit => h.2 i x (by rw [← same]; exact hit)⟩

/-- The state between two parts of a round. Next to the state between two
visits, the three layers are neat. -/
structure Ready (g : graph.Graph) (z : scope.Scopes) (n : Nat) (q : Queue) (s : scope.Scopes)
    (l : Layers) (f : «structure».Facts) (m : budget.Meter) : Prop where
  steady : Steady g z n q s l f m
  room : Schedule.Room q m
  raw : Neat z m l.raw
  lower : Neat z m l.lower
  formation : Neat z m f

/-- The first eight passes of a round keep its state. -/
theorem Ready.passes (h : Ready g z n q s l f m) (seats : Seated g z) :
    ∃ u e w, Passes g s l f q u e w ∧ Ready g z n w s u e m := by
  obtain ⟨u,e,w,calls,state,room,_⟩ := h.steady.passes seats h.room
  have seen := calls
  obtain ⟨a1,q1,e1,a2,q2,e2,b1,q3,e3,b2,q4,e4,c1,q5,e5,q6,e6,q7,e7,e8⟩ := seen
  exact ⟨u,e,w,calls,state,room,
    h.raw.same (Still.cycled (Still.cycled (Still.cycled h.raw.still e1) e2) e7),
    h.lower.same (Still.cycled (Still.cycled (Still.cycled h.lower.still e3) e4) e8),
    h.formation.same (Still.cycled (Still.cycled h.formation.still e5) e6)⟩

/-- The six passes over receivers keep the state as well. -/
theorem Ready.receivers (h : Ready g z n q s l f m) (seats : Seated g z) :
    ∃ u e w, Receivers g s l f q u e w ∧ Ready g z n w s u e m := by
  obtain ⟨u,e,w,calls,state,room,_⟩ := h.steady.receivers seats h.room
  have seen := calls
  obtain ⟨a1,q1,e1,b1,q2,e2,c1,q3,e3,q4,e4,q5,e5,e6⟩ := seen
  exact ⟨u,e,w,calls,state,room,h.raw.same (Still.cycled (Still.cycled h.raw.still e1) e4),
    h.lower.same (Still.cycled (Still.cycled h.lower.still e2) e5),
    h.formation.same (Still.cycled (Still.cycled h.formation.still e3) e6)⟩

/-- The three agreement calls of a round return and keep its state. -/
theorem Ready.observed (h : Ready g z n q s l f m) (seats : Seated g z)
    (few : g.bodies.val.length < Usize.max) (spare : Spare g z m) :
    ∃ b1 u1 t1, «structure».agreement.observe g s l.raw m false = .ok (b1,u1,t1) ∧
    ∃ b2 u2 t2, «structure».agreement.observe g s l.lower t1 false = .ok (b2,u2,t2) ∧
    ∃ b3 u3 t3, «structure».agreement.observe g s f t2 true = .ok (b3,u3,t3) ∧
      Worked m t3 ∧ Ready g z n q s ⟨u1,u2⟩ u3 t3 := by
  have fair : Fair g z l f m := ⟨spare.slack,h.raw.1,h.lower.1,h.formation.1⟩
  obtain ⟨b1,u1,t1,r1,w1,s1,k1,f1,e1⟩ := raw_observed h.steady seats h.room few fair
  obtain ⟨b2,u2,t2,r2,w2,s2,k2,f2,e2⟩ := lower_observed s1 seats k1 few f1
  obtain ⟨b3,u3,t3,r3,w3,s3,k3,f3,e3⟩ := formation_observed s2 seats k2 few f2
  exact ⟨b1,u1,t1,r1,b2,u2,t2,r2,b3,u3,t3,r3,w1.trans (w2.trans w3),s3,k3,
    h.raw.seen e1 f3.raw,h.lower.seen e2 f3.lower,h.formation.seen e3 f3.formation⟩

/-- The pass over unresolved markers keeps the state of a round. -/
theorem Ready.marked (h : Ready g z n q s l f m) :
    ∃ u e w, Layers.keep_markers l g s f q = .ok (u,e,w) ∧ Ready g z n w s u e m := by
  obtain ⟨u,e,w,run,state,room,_⟩ := h.steady.keep_markers h.room
  obtain ⟨raw,lower,formation⟩ :=
    Still.marked ⟨h.raw.still,h.lower.still,h.formation.still⟩ run
  exact ⟨u,e,w,run,state,room,h.raw.same raw,h.lower.same lower,h.formation.same formation⟩

/-- A whole run of the queue and the charge of the round keep its state. -/
theorem Ready.drained (h : Ready g z n q s l f m) (sized : Sized g z n) (count : Usize) :
    ∃ x t v e c y b, Queue.process q g s l f m = .ok (x,t,v,e,c) ∧
      budget.Meter.spend c count = .ok (y,b) ∧ (y = false → b.failure ≠ none) ∧
      (y = true → Ready g z n x t v e b ∧ rest b + count.val ≤ rest m) := by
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
    Still.processed ⟨fun i => by rw [span,span,h.steady.same],h.raw.still,h.lower.still,
      h.formation.still⟩ run
  have grown : ∀ {u v : «structure».Facts}, Neat z m u → Still.Same z u.absent v →
      Neat z b v := by
    intro u v lacks next
    refine ⟨fun _ => ?_,next.2⟩
    rw [next.1]
    have := lacks.1 (calm before)
    omega
  refine ⟨⟨state,places,grown h.raw raw,grown h.lower lower,grown h.formation formation⟩,?_⟩
  unfold rest
  rw [more.cap,cap]
  rw [cap] at room
  omega

/-- A pass that offers every ordered body again keeps the state of a round. -/
theorem Ready.again (h : Ready g z n q s l f m)
    (go : core.slice.iter.Iter graph.Instance → Queue → Result Queue)
    (same : go = (fun it q => run_loop0_loop0 it s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads q) ∨
      go = (fun it q => run_loop0_loop1 it s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads q) ∨
      go = (fun it q => run_loop0_loop2 it s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads q)) :
    ∃ w, go ⟨alloc.vec.Vec.deref s.order,0⟩ q = .ok w ∧ Ready g z n w s l f m := by
  obtain ⟨w,run,state,room,_⟩ := h.steady.reschedule h.room go same
  exact ⟨w,run,state,room,h.raw,h.lower,h.formation⟩

/-- The last step of a round asks for markers only when the queue is empty
and the meter is clean. -/
private theorem marks_runs (h : Ready g z n q s l f m) (o : Bool) :
    (if o = true then do
        let (e,u,w) ← if core.option.Option.is_none m.failure = true then do
            let (u,e,w) ← Layers.keep_markers l g s f q
            ok (e,u,w)
          else ok (f,l,q)
        ok (e,u,m,w)
      else ok (f,l,m,q)) ⦃ fun r => Ready g z n r.2.2.2 s r.2.1 r.1 r.2.2.1 ∧ r.2.2.1 = m ⦄ := by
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

/-- The loop returns, and a clean meter keeps the state of the round. -/
def Ends (g : graph.Graph) (z : scope.Scopes) (n : Nat) (count : Usize) (q : Queue)
    (s : scope.Scopes) (l : Layers) (f : «structure».Facts) (m : budget.Meter) : Prop :=
  run_loop0 g s f l m count q ⦃ t e u b => b.failure = none → ∃ w, Ready g z n w t u e b ⦄

private theorem empty_runs (v : alloc.vec.Vec graph.Instance) :
    alloc.vec.Vec.is_empty v ⦃ b => b = true ↔ v.val = [] ⦄ :=
  returns rfl (by simp)

/-- One round ends the loop, or it goes on in a kept state with less work. -/
theorem Ready.round (h : Ready g z n q s l f m) (sized : Sized g z n) (seats : Seated g z)
    (few : g.bodies.val.length < Usize.max) (count : Usize)
    (spare : ∀ x t v e c b, Queue.process q g s l f m = .ok (x,t,v,e,c) →
      budget.Meter.spend c count = .ok (true,b) → Spare g z b)
    (next : ∀ q s l f b, Ready g z n q s l f b → Spare g z b → q.entries.val ≠ [] →
      rest b + count.val ≤ rest m → Ends g z n count q s l f b) :
    Ends g z n count q s l f m := by
  obtain ⟨x,t,v,e,c,y,b,run,pay,dead,good⟩ := h.drained sized count
  unfold Ends
  cases y with
  | false =>
    obtain ⟨call,bad⟩ := refused_round run pay
    exact returns call (fun clean => absurd clean bad)
  | true =>
  obtain ⟨state,less⟩ := good rfl
  have spare := spare _ _ _ _ _ _ run pay
  obtain ⟨u,e1,q1,calls,state⟩ := state.passes seats
  obtain ⟨a1,p1,c1,a2,p2,c2,b1,p3,c3,b2,p4,c4,d1,p5,c5,p6,c6,p7,c7,c8⟩ := calls
  rw [run_loop0.eq_def,run,bind_ok]
  simp only [uncurry_apply_pair,pay,bind_ok,↓reduceIte,c1,c2,c3,c4,c5,c6,c7,c8]
  refine via _ (empty_runs _) (fun quiet _ => ?_)
  refine via (fun r => Ready g z n r.2.2.2 t ⟨r.2.1,r.2.2.1⟩ r.1 b) ?_ (fun r state => ?_)
  · cases quiet with
    | false => exact returns rfl state
    | true =>
      obtain ⟨u2,e2,q2,calls,state⟩ := state.receivers seats
      obtain ⟨a1,p1,c1,b1,p2,c2,d1,p3,c3,p4,c4,p5,c5,c6⟩ := calls
      simp only [uncurry_apply_pair,bind_ok,↓reduceIte,c1,c2,c3,c4,c5,c6]
      exact returns rfl state
  obtain ⟨e2,a2,b2,q2⟩ := r
  dsimp only at state
  simp only [uncurry_apply_pair]
  have leave : ∀ {q' l' f' b'}, Ready g z n q' t l' f' b' → Worked b b' →
      (do let o ← alloc.vec.Vec.is_empty q'.entries
          if o = true then ok (t,f',l',b') else run_loop0 g t f' l' b' count q')
        ⦃ t e u b => b.failure = none → ∃ w, Ready g z n w t u e b ⦄ := by
    intro q' l' f' b' state more
    refine via _ (empty_runs _) (fun o full => ?_)
    have fewer := more.fewer
    cases o with
    | true => exact returns rfl (fun _ => ⟨q',state⟩)
    | false =>
      exact next _ _ _ _ _ state (spare.later fewer) (fun eq => by simp [eq] at full) (by omega)
  have close : ∀ {q' l' f' b'}, Ready g z n q' t l' f' b' → Worked b b' → ∀ o : Bool,
      (do let (e,u,b',w) ← if o = true then do
              let (e,u,w) ← if core.option.Option.is_none b'.failure = true then do
                  let (u,e,w) ← Layers.keep_markers l' g t f' q'
                  ok (e,u,w)
                else ok (f',l',q')
              ok (e,u,b',w)
            else ok (f',l',b',q')
          let o ← alloc.vec.Vec.is_empty w.entries
          if o = true then ok (t,e,u,b') else run_loop0 g t e u b' count w)
        ⦃ t e u b => b.failure = none → ∃ w, Ready g z n w t u e b ⦄ := by
    intro q' l' f' b' state more o
    refine via _ (marks_runs state o) (fun r kept => ?_)
    obtain ⟨e,u,b',w⟩ := r
    obtain ⟨kept,same⟩ := kept
    dsimp only at kept same
    subst same
    exact leave kept more
  refine via _ (empty_runs _) (fun still _ => ?_)
  cases still with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    exact close state (Worked.refl b) false
  | true =>
    simp only [↓reduceIte]
    split
    · obtain ⟨b1,u1,t1,r1,b2',u2,t2,r2,b3,u3,t3,r3,more,state⟩ := state.observed seats few spare
      simp only [r1,r2,r3,bind_ok,uncurry_apply_pair]
      cases b1 with
      | true =>
        obtain ⟨w,sent,state⟩ := state.again _ (.inl rfl)
        simp only [↓reduceIte,core.slice.Slice.iter,bind_ok,sent]
        refine via _ (empty_runs _) (fun o _ => ?_)
        exact close state more o
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        cases b2' with
        | true =>
          obtain ⟨w,sent,state⟩ := state.again _ (.inr (.inl rfl))
          simp only [↓reduceIte,core.slice.Slice.iter,bind_ok,sent]
          refine via _ (empty_runs _) (fun o _ => ?_)
          exact close state more o
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte]
          cases b3 with
          | true =>
            obtain ⟨w,sent,state⟩ := state.again _ (.inr (.inr rfl))
            simp only [↓reduceIte,core.slice.Slice.iter,bind_ok,sent]
            refine via _ (empty_runs _) (fun o _ => ?_)
            exact close state more o
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte]
            exact close state more true
    · simp only [bind_ok,uncurry_apply_pair]
      exact leave state (Worked.refl b)

/-- The whole loop returns from every kept state with room for its waits. A
round goes on only with an entry in the queue, so some body is ordered and
the charge of the round is not zero. -/
theorem Ready.loop (sized : Sized g z n) (seats : Seated g z)
    (few : g.bodies.val.length < Usize.max) {count : Usize}
    (counted : count.val = z.order.val.length) : ∀ (k : Nat) {q s l f m}, rest m = k →
      Ready g z n q s l f m → Spare g z m → Ends g z n count q s l f m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro q s l f m eq h spare
    refine h.round sized seats few count (fun x t v e c b run pay => ?_)
      (fun q' s' l' f' b state roomy full less => ?_)
    · obtain ⟨_,_,_,_,_,_,_,again,also,_,good⟩ := h.drained sized count
      cases Result.ok_injective (again.symm.trans run)
      cases Result.ok_injective (also.symm.trans pay)
      exact spare.later (by have := (good rfl).2; omega)
    · have some : 0 < count.val := by
        rw [counted]
        cases entries : q'.entries.val with
        | nil => exact absurd entries full
        | cons a _ =>
          exact List.length_pos_of_mem
            (state.steady.enrolled.entries a (by rw [entries]; exact List.mem_cons_self))
      exact ih (rest b) (by omega) rfl state roomy

/-- The loop also returns when only its first charge makes the room. -/
theorem Ready.runs (h : Ready g z n q s l f m) (sized : Sized g z n) (seats : Seated g z)
    (few : g.bodies.val.length < Usize.max) {count : Usize}
    (counted : count.val = z.order.val.length)
    (spare : ∀ x t v e c b, Queue.process q g s l f m = .ok (x,t,v,e,c) →
      budget.Meter.spend c count = .ok (true,b) → Spare g z b) :
    Ends g z n count q s l f m :=
  h.round sized seats few count spare
    (fun _ _ _ _ b state roomy _ _ => Ready.loop sized seats few counted (rest b) rfl state roomy)

end RustM4.Configured.SourceReachedSettlement
