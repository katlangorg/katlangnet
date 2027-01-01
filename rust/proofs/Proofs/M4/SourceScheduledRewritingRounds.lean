import Proofs.M4.SourceScheduledRewritingUnnamed
import Proofs.M4.SourceScheduledResolutionAgree

/-! The whole solver loop keeps the names of all three layers. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas.Std katlang_kernel Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

private theorem alike {g : graph.Graph} {f t : «structure».Facts}
    (h : SourceScheduledResolution.Native.Alike f t) (s : Traced g f) : Traced g t := by
  unfold Traced
  rw [h.2]
  exact s

private theorem last {g : graph.Graph} {s : scope.Scopes} {l : Layers} {f : «structure».Facts}
    {q : Queue} (h : Calm g l f) (m : budget.Meter) :
    Returns (fun p : «structure».Facts × Layers × budget.Meter × Queue =>
        Calm g p.2.1 p.1) (do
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
    obtain ⟨one,two,three⟩ := marked ⟨h.raw,h.lower,h.here⟩ mark
    exact ⟨one,two,three⟩
  cases Result.ok_injective step
  exact h

private theorem marks {g : graph.Graph} {s : scope.Scopes} {l : Layers} {f : «structure».Facts}
    {q : Queue} (h : Calm g l f) (go : Bool) (m : budget.Meter) :
    Returns (fun p : «structure».Facts × Layers × budget.Meter × Queue =>
        Calm g p.2.1 p.1) (if go = true then do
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
/-- Every result of the loop has the spans and the definitions of its start. -/
theorem looped (g : graph.Graph) (count : Usize) : ∀ s x l m q, Calm g l x →
    Returns (fun p => Calm g p.2.2.1 p.2.1) (run_loop0 g s x l m count q) := by
  apply run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s x l m q, Calm g l x →
      Returns (fun p => Calm g p.2.2.1 p.2.1) (loop s x l m q))
  · frame_admissible
  intro loop ih s x l m q h p run
  dsimp only at run
  have leave : ∀ {s : scope.Scopes} {l : Layers} {x : «structure».Facts} {m : budget.Meter}
      {q : Queue} {p}, Calm g l x → (do
      let o ← alloc.vec.Vec.is_empty q.entries
      if o = true then .ok (s,x,l,m) else loop s x l m q) = .ok p →
      Calm g p.2.2.1 p.2.1 := by
    intro s l x m q p h run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact h
    exact ih _ _ _ _ _ h _ run
  obtain ⟨⟨_,_,_,_,_⟩,first,run⟩ := returned run
  have h := processed h first
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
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
  have all : Traced g x2 ∧ Traced g x3 ∧ Traced g x1 := by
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
  have calm : Calm g ⟨x2,x3⟩ x1 := ⟨all.1,all.2.1,all.2.2⟩
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · split at run
    · obtain ⟨⟨_,_,_⟩,o1,run⟩ := returned run
      obtain ⟨⟨_,_,_⟩,o2,run⟩ := returned run
      obtain ⟨⟨_,_,_⟩,o3,run⟩ := returned run
      have calm : Calm g ⟨_,_⟩ _ := ⟨alike (SourceScheduledResolution.Native.observed o1) all.1,
        alike (SourceScheduledResolution.Native.observed o2) all.2.1,
        alike (SourceScheduledResolution.Native.observed o3) all.2.2⟩
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave (marks calm _ _ _ mark) run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave (marks calm _ _ _ mark) run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave (marks calm _ _ _ mark) run
      obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
      exact leave (last calm _ _ mark) run
    obtain ⟨⟨_,_,_⟩,mark,run⟩ := returned run
    cases Result.ok_injective mark
    exact leave calm run
  obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
  cases Result.ok_injective mark
  exact leave calm run

end RustM4.Configured.SourceScheduledRewriting
