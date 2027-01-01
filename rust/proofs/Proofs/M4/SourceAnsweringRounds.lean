import Proofs.M4.SourceAnsweringCycles
import Proofs.M4.SourceAnsweringWork
import Proofs.M4.SourceAnsweringObserve

/-! The rounds of the solver keep its invariant. The two auxiliary tables only
add bodies to the queue. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {g : graph.Graph} {s t : scope.Scopes} {W : World} {f x : Facts}
  {i : graph.Instance} {q w : Queue}

private theorem unwound (s : scope.Scopes) (repeated : Bool) :
    ∀ (path : walk.Pending (graph.Instance × Bool)) f q marks mode, Queued s q →
      Returns (fun p => Queued s p.2.1) (visit_loop1 path s f q marks mode repeated) := by
  apply visit_loop1.fixpoint_induct s repeated
    (motive := fun loop => ∀ (path : walk.Pending (graph.Instance × Bool)) f q marks mode,
      Queued s q → Returns (fun p => Queued s p.2.1) (loop path f q marks mode))
  · frame_admissible
  intro loop ih path f q marks mode h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,pop,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact h
  | some r =>
  obtain ⟨id,member⟩ := r
  obtain ⟨_,_,run⟩ := returned run
  cases repeated with
  | false => exact ih j _ _ _ _ h _ run
  | true =>
    cases mode with
    | Target | Surface | Direct =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,wake,run⟩ := returned run
      exact ih j _ _ _ _ (h.changed wake) _ run
    | Receiver =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,wake,run⟩ := returned run
      exact ih j _ _ _ _ (h.changed wake) _ run
    | DirectReceiver =>
      cases member with
      | false => exact ih j _ _ _ _ h _ run
      | true =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨_,wake,run⟩ := returned run
        exact ih j _ _ _ _ (h.changed wake) _ run

private theorem visited {marks : Slice Colour} {mode : Path} {v} (h : Queued s q)
    (run : solve.visit g s f q marks i mode = .ok (x,w,v)) : Queued s w := by
  rw [solve.visit] at run
  obtain ⟨path,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact unwound s _ _ f q _ mode h (x,w,v) run

private theorem coloured (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) (mode : Path) :
    ∀ it f q ms, Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Returns (fun p => Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ p.2)
        (cycles_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 f q mode ms) := by
  apply cycles_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 mode
    (motive := fun loop => ∀ it f q ms, Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Returns (fun p => Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ p.2) (loop it f q ms))
  · frame_admissible
  intro loop ih it f q ms h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨flag,_,run⟩ := returned run
    cases flag with
    | false => exact ih j _ _ _ h _ run
    | true =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
      exact ih j _ _ _ (visited h step) _ run

/-- A pass over the cycles of any table keeps the queue, and it keeps the state
when the table is the one that the invariant describes. -/
private theorem circled (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts) (q : Queue)
    (mode : Path) (h : Seats s ∧ Queued s q) :
    Returns (fun p => Queued s p.2 ∧ (Stage g s W f → Stage g s W p.1))
      (solve.cycles g s f q mode) := by
  rintro ⟨x,w⟩ run
  refine ⟨?_,fun stage => (Live.cycles ⟨stage,h.1,h.2⟩ run).stage⟩
  rw [solve.cycles] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact coloured g _ _ _ _ _ _ _ _ _ _ _ _ _ mode _ f q _ h.2 (x,w) run

private theorem watched (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts)
    (m : budget.Meter) (b : Bool) (h : Seats s) :
    Returns (fun p => Stage g s W f → Stage g s W p.2.1) (agreement.observe g s f m b) :=
  fun _ run stage => stage.observed h run

private theorem marked (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts) (l : Layers)
    (q : Queue) (h : Live g s W f q) :
    Returns (fun p => Stage g s W p.2.1 ∧ Queued s p.2.2) (Layers.keep_markers l g s f q) :=
  fun _ run => ⟨(h.markers run).stage,(h.markers run).queued⟩

private theorem again0 (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ it q,
    Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Returns (Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩)
        (run_loop0_loop0 it v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 q) := by
  apply run_loop0_loop0.fixpoint_induct v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it q, Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Returns (Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩) (loop it q))
  · frame_admissible
  intro loop ih it q h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,step,run⟩ := returned run
    exact ih j _ (h.schedule step) _ run

private theorem again1 (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ it q,
    Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Returns (Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩)
        (run_loop0_loop1 it v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 q) := by
  apply run_loop0_loop1.fixpoint_induct v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it q, Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Returns (Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩) (loop it q))
  · frame_admissible
  intro loop ih it q h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,step,run⟩ := returned run
    exact ih j _ (h.schedule step) _ run

private theorem again2 (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ it q,
    Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Returns (Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩)
        (run_loop0_loop2 it v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 q) := by
  apply run_loop0_loop2.fixpoint_induct v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it q, Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Returns (Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩) (loop it q))
  · frame_admissible
  intro loop ih it q h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,step,run⟩ := returned run
    exact ih j _ (h.schedule step) _ run

private theorem fork {α β γ : Type} {P : γ → Prop} {call : Result (Facts × α × β × Queue)}
    {next : Facts × α × β × Queue → Result γ} (g : graph.Graph) (s : scope.Scopes) (W : World)
    (branch : Returns (fun p => Stage g s W p.1 ∧ Queued s p.2.2.2) call)
    (tail : ∀ a, Stage g s W a.1 ∧ Queued s a.2.2.2 → Returns P (next a)) :
    Returns P (Aeneas.Std.bind call next) :=
  Deferred.combine branch tail

private theorem split3 {γ : Type} {P : γ → Prop} {call : Result (Facts × Layers × Queue)}
    {next : Facts × Layers × Queue → Result γ} (g : graph.Graph) (s : scope.Scopes) (W : World)
    (branch : Returns (fun p => Stage g s W p.1 ∧ Queued s p.2.2) call)
    (tail : ∀ a, Stage g s W a.1 ∧ Queued s a.2.2 → Returns P (next a)) :
    Returns P (Aeneas.Std.bind call next) :=
  Deferred.combine branch tail

set_option maxHeartbeats 4800000 in
/-- All rounds of the solver keep the invariant. -/
theorem rounds (g : graph.Graph) (count : Usize) (o : scope.Scopes) :
    ∀ s f l m q, Live g s W f q → Shifted o s →
      Returns (fun p => Stage g p.1 W p.2.1 ∧ Shifted o p.1)
        (solve.run_loop0 g s f l m count q) := by
  apply solve.run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s f l m q, Live g s W f q → Shifted o s →
      Returns (fun p => Stage g p.1 W p.2.1 ∧ Shifted o p.1) (loop s f l m q))
  · frame_admissible
  intro loop ih s f l m q h far
  dsimp only
  refine thread (fun (h : Live g s W f q) => (fun p run => h.process run :
    Returns (fun p => Live g p.2.1 W p.2.2.2.1 p.1 ∧ Shifted s p.2.1)
      (Queue.process q g s l f m))) h ?_
  rintro ⟨q1,s1,l1,f1,m1⟩ ⟨⟨stage,seats,queued⟩,shift⟩
  dsimp only at stage seats queued shift
  have far := far.trans shift
  clear h shift
  repeat' first
    | exact ih _ _ _ _ _ ⟨by assumption,by assumption,by assumption⟩ (by assumption)
    | (refine thread (circled g _ W _ _ _) ⟨by assumption,by assumption⟩ ?_
       rintro ⟨_,_⟩ ⟨queued',more⟩
       first
         | (have stage' := more (by assumption); clear more)
         | clear more
       dsimp only at *)
    | (refine thread (watched g _ W _ _ _) (by assumption) ?_
       rintro ⟨_,_,_⟩ more
       first
         | (have stage' := more (by assumption); clear more)
         | clear more
       dsimp only at *)
    | (refine thread (marked g _ W _ _ _) ⟨by assumption,by assumption,by assumption⟩ ?_
       rintro ⟨_,_,_⟩ ⟨stage',queued'⟩
       dsimp only at *)
    | (refine thread (again0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (by assumption) ?_; intro _ queued')
    | (refine thread (again1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (by assumption) ?_; intro _ queued')
    | (refine thread (again2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (by assumption) ?_; intro _ queued')
    | (refine fork g s1 W ?_ ?_ <;> [skip; (rintro ⟨_,_,_,_⟩ ⟨stage',queued'⟩; dsimp only at *)])
    | (refine split3 g s1 W ?_ ?_ <;> [skip; (rintro ⟨_,_,_⟩ ⟨stage',queued'⟩; dsimp only at *)])
    | (refine Deferred.final ?_; exact ⟨by assumption,by assumption⟩)
    | root_step

end RustM4.Configured.SourceAnswering
