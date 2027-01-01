import Proofs.M4.SourceLocatingSteps

/-! The rounds of the solver keep every stored handle. Its end publishes the
inputs once more and projects each level a last time. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)
open SourceScheduledSettlement (Reads)
open SourceScheduledReports (Stands)

variable {g : graph.Graph} {f t : «structure».Facts}

private theorem last_targets (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x c, Lodged g x → Returns (fun p => Lodged g p.1)
      (project_final_loop0_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x c) := by
  apply project_final_loop0_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x c, Lodged g x → Returns (fun p => Lodged g p.1) (loop it x c))
  · frame_admissible
  intro loop ih it x c h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨⟨_,_,_⟩,target,run⟩ := returned run
    exact ih j _ _ (h.target target) _ run

private theorem last_bodies (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (levels : v.val.length = g.bodies.val.length) :
    ∀ it x m, Lodged g x → Returns (fun p => Lodged g p.1)
      (project_final_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m) := by
  apply project_final_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x m, Lodged g x → Returns (fun p => Lodged g p.1) (loop it x m))
  · frame_admissible
  intro loop ih it x m h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨paid,_⟩,_,run⟩ := returned run
    cases paid with
    | false => cases Result.ok_injective run; exact h
    | true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,new,run⟩ := returned run
      obtain ⟨⟨_,_⟩,project,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,targets,run⟩ := returned run
      have next := last_targets g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (h.project (fair_new new) levels project).1 _ targets
      obtain ⟨⟨kept,_⟩,_,run⟩ := returned run
      cases kept with
      | false => cases Result.ok_injective run; exact next
      | true => exact ih j _ _ next _ run

private theorem recovered (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Lodged g x → Returns (Lodged g)
      (deferred.Facts.recover_opened_loop it x g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply deferred.Facts.recover_opened_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Lodged g x → Returns (Lodged g) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih j x h _ run
    obtain ⟨y,_,run⟩ := returned run
    split at run
    · exact ih j x h _ run
    split at run
    case isFalse => exact ih j x h _ run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case isFalse => exact ih j x h _ run
    cases row : y.row <;> simp only [row] at run
    case none => exact ih j x h _ run
    case some =>
      obtain ⟨r,_,run⟩ := returned run
      cases found : r.resolution <;> simp only [found] at run <;> try exact ih j x h _ run
      split at run
      · exact ih j x h _ run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,known⟩,_,run⟩ := returned run
      cases known with
      | false => exact ih j x h _ run
      | true =>
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        obtain ⟨_,ends,run⟩ := returned run
        exact ih j _ ((h.edit write _).endpoint ends) _ run

private theorem names_out0 (g : graph.Graph) (i : graph.Instance) :
    ∀ it s, Seated g s → Returns (Seated g) (finish_loop0_loop0 it s i) := by
  apply finish_loop0_loop0.fixpoint_induct i
    (motive := fun loop => ∀ it s, Seated g s → Returns (Seated g) (loop it s))
  · frame_admissible
  intro loop ih it s h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    exact ih _ _ (h.exclude step) _ run

private theorem names_out1 (g : graph.Graph) (i : graph.Instance) :
    ∀ it s, Seated g s → Returns (Seated g) (finish_loop0_loop1 it s i) := by
  apply finish_loop0_loop1.fixpoint_induct i
    (motive := fun loop => ∀ it s, Seated g s → Returns (Seated g) (loop it s))
  · frame_admissible
  intro loop ih it s h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    exact ih _ _ (h.exclude step) _ run

private theorem ended (low : Lodged g f) : ∀ s b i, Seated g s →
    Returns (fun p => p.1.val.length = g.bodies.val.length ∧
      ∀ b ∈ p.2.2.2.2.2.2.2.2.2.1.entries.val, b.capture.name.val < g.names.words.val.length)
      (finish_loop0 g s f b i) := by
  apply finish_loop0.fixpoint_induct g f
    (motive := fun loop => ∀ s b i, Seated g s →
      Returns (fun p => p.1.val.length = g.bodies.val.length ∧
        ∀ b ∈ p.2.2.2.2.2.2.2.2.2.1.entries.val, b.capture.name.val < g.names.words.val.length)
        (loop s b i))
  · frame_admissible
  intro loop ih s b i h p run
  dsimp only at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨h.levels,h.names⟩
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih _ _ _ h _ run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,out,run⟩ := returned run
        obtain ⟨_,publish,run⟩ := returned run
        exact ih _ _ _ ((names_out0 g id _ s h _ out).publish low publish) _ run
      obtain ⟨_,publish,run⟩ := returned run
      exact ih _ _ _ (h.publish low publish) _ run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,out,run⟩ := returned run
    obtain ⟨_,publish,run⟩ := returned run
    exact ih _ _ _ ((names_out1 g id _ s h _ out).publish low publish) _ run

/-- The end of the solver keeps every stored handle. -/
theorem finished {s u : scope.Scopes} {m c : budget.Meter} (h : Lodged g f) (seat : Seated g s)
    (run : finish g s f m = .ok (u,t,c)) : Lodged g t ∧ Seated g u := by
  unfold solve.finish at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,first,run⟩ := returned run
  obtain ⟨levels,names⟩ := ended h s _ _ seat _ first
  obtain ⟨⟨x,_⟩,last,run⟩ := returned run
  have held : Lodged g x := by
    rw [project_final] at last
    obtain ⟨_,_,last⟩ := returned last
    exact last_bodies g _ _ _ _ _ _ _ _ _ _ _ _ _ levels _ _ _ h _ last
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run
    exact ⟨held,levels,names⟩
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run
      exact ⟨held.same,levels,names⟩
    · obtain ⟨_,back,run⟩ := returned run
      cases Result.ok_injective run
      rw [deferred.Facts.recover_opened] at back
      obtain ⟨_,_,back⟩ := returned back
      have last := recovered g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held _ back
      exact ⟨last.same,levels,names⟩
  · cases Result.ok_injective run
    exact ⟨held.same,levels,names⟩

private theorem last {g : graph.Graph} {s : scope.Scopes} {l : Layers} {f : «structure».Facts}
    {q : Queue} (h : Layered g l f) (m : budget.Meter) :
    Returns (fun p : «structure».Facts × Layers × budget.Meter × Queue =>
        Layered g p.2.1 p.1) (do
        let c := core.option.Option.is_none m.failure
        let (f8,l8,q8) ← if c = true then do
            let (l9,f9,q9) ← Layers.keep_markers l g s f q
            .ok (f9,l9,q9)
          else .ok (f,l,q)
        .ok (f8,l8,m,q8)) := by
  intro p run
  obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
  cases Result.ok_injective run
  split at step
  · obtain ⟨⟨_,_,_⟩,mark,step⟩ := returned step
    cases Result.ok_injective step
    obtain ⟨one,two,three⟩ := marked_layers ⟨h.raw,h.lower,h.here⟩ mark
    exact ⟨one,two,three⟩
  cases Result.ok_injective step
  exact h

private theorem marks {g : graph.Graph} {s : scope.Scopes} {l : Layers} {f : «structure».Facts}
    {q : Queue} (h : Layered g l f) (go : Bool) (m : budget.Meter) :
    Returns (fun p : «structure».Facts × Layers × budget.Meter × Queue =>
        Layered g p.2.1 p.1) (if go = true then do
        let c := core.option.Option.is_none m.failure
        let (f8,l8,q8) ← if c = true then do
            let (l9,f9,q9) ← Layers.keep_markers l g s f q
            .ok (f9,l9,q9)
          else .ok (f,l,q)
        .ok (f8,l8,m,q8)
      else .ok (f,l,m,q)) := by
  intro p run
  split at run
  · exact last h m p run
  cases Result.ok_injective run
  exact h

set_option maxHeartbeats 3000000 in
/-- Every result of the loop keeps the handles of its start. -/
theorem looped_rounds (g : graph.Graph) (reads : Reads g) (count : Usize) : ∀ s x l m q,
    Layered g l x → Seated g s →
      Returns (fun p => Layered g p.2.2.1 p.2.1 ∧ Seated g p.1) (run_loop0 g s x l m count q) := by
  apply run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s x l m q, Layered g l x → Seated g s →
      Returns (fun p => Layered g p.2.2.1 p.2.1 ∧ Seated g p.1) (loop s x l m q))
  · frame_admissible
  intro loop ih s x l m q h seat p run
  dsimp only at run
  have leave : ∀ {s : scope.Scopes} {l : Layers} {x : «structure».Facts} {m : budget.Meter}
      {q : Queue} {p}, Layered g l x → Seated g s → (do
      let o ← alloc.vec.Vec.is_empty q.entries
      if o = true then .ok (s,x,l,m) else loop s x l m q) = .ok p →
      Layered g p.2.2.1 p.2.1 ∧ Seated g p.1 := by
    intro s l x m q p h seat run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact ⟨h,seat⟩
    exact ih _ _ _ _ _ h seat _ run
  obtain ⟨⟨_,_,_,_,_⟩,first,run⟩ := returned run
  obtain ⟨h,seat⟩ := processed h reads seat first
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse => cases Result.ok_injective run; exact ⟨h,seat⟩
  obtain ⟨⟨_,_⟩,c1,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c2,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c3,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c4,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c5,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c6,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c7,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c8,run⟩ := returned run
  have raw := cycled (cycled (cycled h.raw c1) c2) c7
  have lower := cycled (cycled (cycled h.lower c3) c4) c8
  have here := cycled (cycled h.here c5) c6
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x1,x2,x3,_⟩,more,run⟩ := returned run
  have all : Lodged g x2 ∧ Lodged g x3 ∧ Lodged g x1 := by
    split at more
    · obtain ⟨⟨_,_⟩,d1,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d2,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d3,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d4,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d5,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d6,more⟩ := returned more
      cases Result.ok_injective more
      exact ⟨cycled (cycled raw d1) d4,cycled (cycled lower d2) d5,cycled (cycled here d3) d6⟩
    cases Result.ok_injective more
    exact ⟨raw,lower,here⟩
  clear raw lower here
  have calm : Layered g ⟨x2,x3⟩ x1 := ⟨all.1,all.2.1,all.2.2⟩
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · split at run
    · obtain ⟨⟨_,_,_⟩,o1,run⟩ := returned run
      obtain ⟨⟨_,_,_⟩,o2,run⟩ := returned run
      obtain ⟨⟨_,_,_⟩,o3,run⟩ := returned run
      have calm : Layered g ⟨_,_⟩ _ := ⟨all.1.agree o1,
        all.2.1.agree o2,
        all.2.2.agree o3⟩
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave (marks calm _ _ _ mark) seat run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave (marks calm _ _ _ mark) seat run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave (marks calm _ _ _ mark) seat run
      obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
      exact leave (last calm _ _ mark) seat run
    obtain ⟨⟨_,_,_⟩,mark,run⟩ := returned run
    cases Result.ok_injective mark
    exact leave calm seat run
  obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
  cases Result.ok_injective mark
  exact leave calm seat run

end RustM4.Configured.SourceLocating
