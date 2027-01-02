import Proofs.M4.SourceGainingChecks

/-! The evidence answers its questions. One step takes one open question and
adds only paid ones, so the open questions and the storage that can still be
paid fall together. After a stop the open questions run out. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {z : budget.Meter}
  {b n : Nat} {u : katlang_kernel.«structure».gain.Uses} {e : «structure».gain.Evidence}

private theorem answers (v : Detector g p s f) (few : total occurrences s.levels.val ≤ Usize.max)
    (limit : z.max_storage.val ≤ 16777216) (behind : Bool) : ∀ (n : Nat)
    (u : katlang_kernel.«structure».gain.Uses) (e : «structure».gain.Evidence), Ready g s z b n u e →
    ∃ y w, katlang_kernel.«structure».gain.Evidence.settle_loop1 e p s f u behind =
        .ok (y.absent,y.bound,y.rows,y.supplied,y.claims,y.reasons,y.todo,y.ready,w) ∧
      Ready g s z b n w y := by
  intro n
  induction n with
  | zero =>
    intro u e h
    obtain ⟨ts,rs,good,few1⟩ := h.proof
    cases ts with
    | cons t ts => simp at few1
    | nil =>
      refine ⟨e,u,?_,h⟩
      rw [katlang_kernel.«structure».gain.Evidence.settle_loop1.eq_def,good.todo.nil,bind_ok]
      rfl
  | succ n ih =>
    intro u e h
    obtain ⟨ts,rs,good,few1⟩ := h.proof
    have on : ∀ (w : katlang_kernel.«structure».gain.Uses) (y : «structure».gain.Evidence),
        Ready g s z b n w y →
        katlang_kernel.«structure».gain.Evidence.settle_loop1 y p s f w behind ⦃ r => ∃ y1 w1,
          r = (y1.absent,y1.bound,y1.rows,y1.supplied,y1.claims,y1.reasons,y1.todo,y1.ready,w1) ∧
          Ready g s z b (n+1) w1 y1 ⦄ := by
      intro w y h1
      obtain ⟨y1,w1,run,h2⟩ := ih w y h1
      obtain ⟨ts1,rs1,good1,few2⟩ := h2.proof
      exact returns run ⟨y1,w1,rfl,h2.uses,h2.paid,ts1,rs1,good1,few2.trans (Nat.le_succ n)⟩
    suffices goal : katlang_kernel.«structure».gain.Evidence.settle_loop1 e p s f u behind ⦃ r => ∃ y1 w1,
        r = (y1.absent,y1.bound,y1.rows,y1.supplied,y1.claims,y1.reasons,y1.todo,y1.ready,w1) ∧
        Ready g s z b (n+1) w1 y1 ⦄ by
      obtain ⟨_,run,y,w,rfl,last⟩ := finishes goal
      exact ⟨y,w,run,last⟩
    rw [katlang_kernel.«structure».gain.Evidence.settle_loop1.eq_def]
    cases ts with
    | nil =>
      rw [good.todo.nil,bind_ok]
      exact returns rfl ⟨e,u,rfl,h⟩
    | cons t ts =>
      obtain ⟨q,pop,rest⟩ := good.todo.pop
      obtain ⟨claim,c⟩ := t
      have asked := good.asked.2 _ List.mem_cons_self
      have size := good.asked.1
      rw [List.length_cons] at few1 size
      have h1 : Ready g s z b n u {e with todo := q} := by
        refine ⟨h.uses,h.paid,ts,rs,{good with todo := rest, asked := ?_},by omega⟩
        exact ⟨by omega,fun t hit => good.asked.2 t (List.mem_cons_of_mem _ hit)⟩
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      cases c with
      | Absent i k =>
        dsimp only
        refine via _ (h1.check v few limit asked.1 claim k asked.2 behind false) ?_
        rintro ⟨e1,u1⟩ h2
        simp only [uncurry_apply_pair]
        exact on u1 e1 h2
      | Bound i k =>
        dsimp only
        refine via _ (h1.check v few limit asked.1 claim k asked.2 behind true) ?_
        rintro ⟨e1,u1⟩ h2
        simp only [uncurry_apply_pair]
        exact on u1 e1 h2
      | Row i =>
        have low : i.val < g.bodies.val.length := asked
        dsimp only
        refine via _ (lone_runs v.held low) (fun o at_ => ?_)
        cases o with
        | none => exact on u _ h1
        | some row =>
          dsimp only
          refine via _ (v.route low (at_ row rfl) true) ?_
          rintro ⟨d,needs⟩ need
          simp only [uncurry_apply_pair]
          split
          · refine via _ (h1.support limit claim (alloc.vec.Vec.deref needs) need.asked) ?_
            rintro ⟨e1,m⟩ h2
            simp only [uncurry_apply_pair]
            exact on _ e1 h2
          · exact on u _ h1
      | Supplied i k =>
        dsimp only
        refine via _ (h1.supplies v few limit asked.1 claim k asked.2) ?_
        rintro ⟨d,u1,e1⟩ h2
        simp only [uncurry_apply_pair]
        exact on u1 e1 h2

private theorem questions {m : Nat} {rs : List Usize} : ∀ (xs : List «structure».gain.Check)
    (it : Iter «structure».gain.Check) (b : Nat) (e : «structure».gain.Evidence)
    (ts : List (Usize × «structure».gain.Check)) (roots : alloc.vec.Vec Usize), Rest it xs →
    (∀ c ∈ xs, Asked g c) → Backed g b e ts rs → b + xs.length ≤ m → m < Usize.max →
    roots.val.length ≤ b →
    «structure».gain.Evidence.settle_loop0 it e roots ⦃ r => ∃ us,
      Backed g (b+xs.length) r.1 us rs ∧ us.length ≤ ts.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it b e ts roots rest _ h _ _ _
    rw [«structure».gain.Evidence.settle_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ts,h,le_rfl⟩
  | cons c xs ih =>
    intro it b e ts roots rest ok h fits top short
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [List.length_cons] at fits
    obtain ⟨i,u,us,run,good,_,_,few⟩ := h.ask (by omega) (ok c List.mem_cons_self)
    obtain ⟨more,push,eq⟩ := RustM2.push roots i (by omega)
    rw [«structure».gain.Evidence.settle_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    rw [push,bind_ok]
    obtain ⟨r,done,ws,last,size⟩ := finishes (ih next (b+1) u us more later
      (fun x hit => ok x (List.mem_cons_of_mem _ hit)) good (by omega) top
      (by rw [eq,List.length_append,List.length_singleton]; omega))
    refine returns done ⟨ws,last.weaken (by rw [List.length_cons]; omega),?_⟩
    rw [List.length_cons]
    omega

private theorem verdict (e : «structure».gain.Evidence) : ∀ (xs : List Usize) (it : Iter Usize)
    (fixed : Bool), Rest it xs → «structure».gain.Evidence.settle_loop2 it e fixed ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it fixed rest
    rw [«structure».gain.Evidence.settle_loop2.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons x xs ih =>
    intro it fixed rest
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [«structure».gain.Evidence.settle_loop2.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · refine via _ (known_runs e x) (fun c _ => ?_)
      exact ih next c later
    · exact ih next false later

/-- The evidence answers a list of questions and stays ready for the next. -/
theorem Ready.settle (h : Ready g s z b n u e) (v : Detector g p s f)
    (few : total occurrences s.levels.val ≤ Usize.max) (limit : z.max_storage.val ≤ 16777216)
    (behind : Bool) (needs : Slice «structure».gain.Check) (ok : ∀ c ∈ needs.val, Asked g c) :
    katlang_kernel.«structure».gain.Evidence.settle e p s f u behind needs
      ⦃ r => Ready g s z b n r.2.2 r.2.1 ⦄ := by
  obtain ⟨ts,rs,good,few1⟩ := h.proof
  have space := small limit
  unfold katlang_kernel.«structure».gain.Evidence.settle
  dsimp only
  refine via _ (h.uses.clock.allocate _) ?_
  rintro ⟨c,m⟩ ⟨clock,more,paid⟩
  simp only [uncurry_apply_pair]
  cases c with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    exact returns rfl (h.meter clock more)
  | true =>
    simp only [↓reduceIte]
    have cost := paid rfl
    have fits := clock.paid
    have len : (Slice.len needs).val = needs.val.length := by simp
    dsimp only at cost fits more clock
    rw [len] at cost
    have iter : core.slice.Slice.iter needs = .ok ⟨needs,0⟩ := rfl
    rw [iter,bind_ok]
    refine via _ (questions (m := m.storage.val) needs.val ⟨needs,0⟩ _ e ts
      (alloc.vec.Vec.new Usize) (rest_start needs) ok good (by omega) (by omega) (by simp)) ?_
    rintro ⟨e1,roots⟩ ⟨us,good1,few2⟩
    have h1 : Ready g s z b n {u with meter := m} e1 := by
      refine ⟨h.uses.meter clock,h.paid.trans more,us,rs,good1.weaken (by dsimp only; omega),?_⟩
      dsimp only
      omega
    simp only [uncurry_apply_pair]
    obtain ⟨y,w,run,h2⟩ := answers v few limit behind n _ e1 h1
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    have same : («structure».gain.Evidence.mk y.absent y.bound y.rows y.supplied y.claims y.reasons
      y.todo y.ready) = y := rfl
    rw [same]
    refine via _ (h2.propagate limit) (fun y1 h3 => ?_)
    refine via _ (iter_runs roots) (fun it rest => ?_)
    refine via _ (verdict y1 _ it true rest) (fun fixed _ => ?_)
    split <;> exact returns rfl h3

end RustM4.Configured.SourceGaining
