import Proofs.M4.SourceAnsweringClose
import Proofs.M4.SourceAnsweringStep

/-! The observation of a closed cover rules out a name for a level only when
nobody in the cover offers it. It changes nothing else that the invariant of
the solver reads. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».agreement
open katlang_kernel.«structure».solve (Changes)

variable {g : graph.Graph} {s : scope.Scopes} {f x : Facts} {W : World} {cover : Cover}
  {i : graph.Instance} {n : graph.Name} {c d : Changes} {m u : budget.Meter} {flag : Bool}

private theorem current_seat (run : scope.Scopes.current s i = .ok true) : Seat s i := by
  unfold scope.Scopes.current at run
  obtain ⟨o,read,run⟩ := returned run
  have hit := item_read read
  cases o with
  | none => cases Result.ok_injective run
  | some level =>
    dsimp only at run
    split at run
    next more =>
      refine ⟨core.num.Usize.saturating_sub
        (core.num.Usize.saturating_sub level.serial s.earlier) 1#usize,?_⟩
      unfold scope.Scopes.place
      rw [level_iff.mpr hit,bind_ok]
      simp only [more,↓reduceIte,lift,bind_ok]
    · cases Result.ok_injective run

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {a : α} (push : v.push a = .ok w) :
    w.val ≠ [] := by
  rw [appended push]
  simp

private theorem through_names (p v v1 b i1 i2 i3 i4 i5 o b1) (seen : scope.Index Unit)
    (index : Aligned s.properties) (table : Aligned i5) (keys : Aligned seen) :
    ∀ it (found : alloc.vec.Vec graph.Member), ∀ xs, Rest it xs →
      Returns (fun out => out.val = [] → found.val = [] ∧ ∀ k ∈ xs, Entry seen k 0#usize () →
        ∀ m, ¬Lookup.Shown g s ⟨p,v,v1,b,i1,i2,i3,i4,i5,o,b1⟩ k n (some m))
        (Set.offered_loop0 it seen g s p v v1 b i1 i2 i3 i4 i5 o b1 n found) := by
  apply Set.offered_loop0.fixpoint_induct seen g s p v v1 b i1 i2 i3 i4 i5 o b1 n
    (motive := fun loop => ∀ it (found : alloc.vec.Vec graph.Member), ∀ xs, Rest it xs →
      Returns (fun out => out.val = [] → found.val = [] ∧ ∀ k ∈ xs, Entry seen k 0#usize () →
        ∀ m, ¬Lookup.Shown g s ⟨p,v,v1,b,i1,i2,i3,i4,i5,o,b1⟩ k n (some m)) (loop it found))
  · frame_admissible
  intro loop ih it found xs rest out run
  dsimp only at run
  obtain ⟨⟨o1,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨a,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    exact fun empty => ⟨empty,nofun⟩
  subst some_ eq
  obtain ⟨o2,get,run⟩ := returned run
  obtain ⟨o2',get',exact_⟩ := Ownership.indexed keys a 0#usize
  cases Result.ok_injective (get.symm.trans get')
  cases o2 with
  | none =>
    simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at run
    intro empty
    obtain ⟨first,all⟩ := ih j found ys later out run empty
    refine ⟨first,fun k mem entry => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact nomatch (exact_ ()).mpr entry
    · exact all k mem entry
  | some w =>
    simp only [core.option.Option.is_some,Option.isSome_some,↓reduceIte] at run
    obtain ⟨o3,look,run⟩ := returned run
    cases o3 with
    | none =>
      intro empty
      obtain ⟨first,all⟩ := ih j found ys later out run empty
      refine ⟨first,fun k mem entry m show_ => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · cases Result.ok_injective (look.symm.trans (show_.run index table))
      · exact all k mem entry m show_
    | some q =>
      obtain ⟨found1,push,run⟩ := returned run
      intro empty
      exact (pushed push (ih j found1 ys later out run empty).1).elim

private theorem through_bodies (p v v1 b i1 i2 i3 i4 i5 o b1)
    (index : Aligned s.properties) (table : Aligned i5) :
    ∀ it (found : alloc.vec.Vec graph.Member), ∀ xs, Rest it xs →
      Returns (fun out => out.val = [] → found.val = [] ∧ ∀ k ∈ xs,
        ∀ m, ¬Lookup.Shown g s ⟨p,v,v1,b,i1,i2,i3,i4,i5,o,b1⟩ k n (some m))
        (Set.offered_loop1 it g s p v v1 b i1 i2 i3 i4 i5 o b1 n found) := by
  apply Set.offered_loop1.fixpoint_induct g s p v v1 b i1 i2 i3 i4 i5 o b1 n
    (motive := fun loop => ∀ it (found : alloc.vec.Vec graph.Member), ∀ xs, Rest it xs →
      Returns (fun out => out.val = [] → found.val = [] ∧ ∀ k ∈ xs,
        ∀ m, ¬Lookup.Shown g s ⟨p,v,v1,b,i1,i2,i3,i4,i5,o,b1⟩ k n (some m)) (loop it found))
  · frame_admissible
  intro loop ih it found xs rest out run
  dsimp only at run
  obtain ⟨⟨o1,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨a,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    exact fun empty => ⟨empty,nofun⟩
  subst some_ eq
  obtain ⟨o3,look,run⟩ := returned run
  cases o3 with
  | none =>
    intro empty
    obtain ⟨first,all⟩ := ih j found ys later out run empty
    refine ⟨first,fun k mem m show_ => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · cases Result.ok_injective (look.symm.trans (show_.run index table))
    · exact all k mem m show_
  | some q =>
    obtain ⟨found1,push,run⟩ := returned run
    intro empty
    exact (pushed push (ih j found1 ys later out run empty).1).elim

/-- An empty result of the search is complete. -/
private theorem silent {a : agreement.Set} {v : alloc.vec.Vec graph.Member} (ready : Ready g s f)
    (good : Good a) (run : Set.offered a g s f n c = .ok (some v,d)) (empty : v.val = []) :
    ∀ b ∈ a.ids.val, ∀ m, ¬Lookup.Shown g s f b n (some m) := by
  obtain ⟨p,v',v1,b,i1,i2,i3,i4,i5,o,b1⟩ := f
  unfold Set.offered at run
  obtain ⟨names,declared,run⟩ := returned run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨yes,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨it,start,run⟩ := returned run
      obtain ⟨found,loop,run⟩ := returned run
      have last := Result.ok_injective run
      simp only [Prod.mk.injEq,Option.some.injEq] at last
      obtain ⟨rfl,_⟩ := last
      unfold opens.Offers.impl.declaring at declared
      obtain ⟨list,read,declared⟩ := returned declared
      have read := item_read read
      cases list with
      | none => simp at declared
      | some list =>
        cases Result.ok_injective declared
        have rest : Rest it list.val := by
          cases Result.ok_injective start
          simpa using rest_start (alloc.vec.Vec.deref list)
        have all := (through_names _ _ _ _ _ _ _ _ _ _ _ a.seen ready.properties ready.offered
          good.keys it _ list.val rest _ loop empty).2
        intro k mem m show_
        exact all k ((ready.told n list read).2 k m show_) ((good.same k).mpr mem) m show_
    · cases Result.ok_injective run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨yes,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨it,start,run⟩ := returned run
      obtain ⟨found,loop,run⟩ := returned run
      have last := Result.ok_injective run
      simp only [Prod.mk.injEq,Option.some.injEq] at last
      obtain ⟨rfl,_⟩ := last
      cases Result.ok_injective start
      exact (through_bodies p v' v1 b i1 i2 i3 i4 i5 o b1 ready.properties ready.offered
        _ _ a.ids.val (by simpa using rest_start (alloc.vec.Vec.deref a.ids)) _ loop empty).2
    · cases Result.ok_injective run

/-- The invariant while the result of a closed cover is written down. -/
private structure Ruled (g : graph.Graph) (s : scope.Scopes) (W : World) (cover : Cover)
    (f : Facts) : Prop where
  sound : Sound g s W f
  good : ∀ b alt, Cover.at cover s b = .ok (some alt) → Good alt.opens
  seated : ∀ b, Seat s b → ∃ alt, Cover.at cover s b = .ok (some alt)
  rule : ∀ i alt n, i ∈ s.order.val → Cover.at cover s i = .ok (some alt) →
    (∀ b ∈ alt.opens.ids.val, ∀ m, ¬W.has true b n m) → Covered g s W f i n

private theorem Ruled.still (h : Ruled g s W cover f) (sums : x.summaries = f.summaries)
    (sound : Sound g s W x) : Ruled g s W cover x := by
  refine ⟨sound,h.good,h.seated,fun i alt n mem at_ none_ => ?_⟩
  have last := h.rule i alt n mem at_ none_
  simpa only [Covered,Known,sums] using last

/-- A pair that the cover justifies joins the excluded names. -/
private theorem Ruled.added {t : scope.Index Unit} {fresh : Bool} (h : Ruled g s W cover f)
    (mem : i ∈ s.order.val) (fine : Covered g s W f i n)
    (run : scope.Index.insert f.absent i n () = .ok (fresh,t)) :
    Ruled g s W cover {f with absent := t} := by
  obtain ⟨aligned,_,pairs,_⟩ := Lookup.posted_unit h.sound.absent run
  have sound := h.sound
  refine h.still rfl ?_
  exact {
    ready := ⟨sound.ready.properties,sound.ready.indexed,sound.ready.offered,
      fun n v read => ⟨(sound.ready.told n v read).1,fun k m show_ =>
        (sound.ready.told n v read).2 k m ((shown_same (s := s) (t := s) (f := f)
          (x := {f with absent := t}) rfl rfl).mpr show_)⟩⟩
    same := sound.same
    provided := sound.provided
    absent := aligned
    answers := sound.answers
    lists := sound.lists
    sure := by
      intro j k r hit
      obtain ⟨a,read,rest⟩ := sound.sure j k r hit
      refine ⟨a,read,rest.imp ?_ ?_⟩
      · rintro ⟨closed,ms,offers,eq⟩
        exact ⟨closed,ms,(offers_same (s := s) (t := s) (f := f) (x := {f with absent := t}) rfl
          rfl).mp offers,eq⟩
      · rintro ⟨out,eq⟩
        exact ⟨(pairs j k).mpr (.inl out),eq⟩
    bare := sound.bare
    own := sound.own
    plain := sound.plain
    opened := sound.opened
    reached := sound.reached
    covered := by
      intro j k hit
      rcases (pairs j k).mp hit with old | ⟨rfl,rfl⟩
      · exact sound.covered j k old
      · exact ⟨mem,fine⟩ }

private theorem Ruled.excluded (h : Ruled g s W cover f) (seats : Seats s)
    (run : Cover.exclude_open cover g s f i n c = .ok (flag,x,d)) : Ruled g s W cover x := by
  unfold Cover.exclude_open at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact h
  obtain ⟨now,here,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  next now_ =>
    obtain ⟨absent,_,run⟩ := returned run
    by_cases found : core.option.Option.is_some absent = true
    · simp only [ite_eq_left found] at run
      cases Result.ok_injective run; exact h
    simp only [ite_eq_right found] at run
    obtain ⟨⟨o,e⟩,offer,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some v =>
      obtain ⟨empty,is,run⟩ := returned run
      cases empty with
      | false => cases Result.ok_injective run; exact h
      | true =>
        obtain ⟨⟨fresh,t⟩,write,run⟩ := returned run
        cases Result.ok_injective run
        have seat : Seat s i := current_seat (now_ ▸ here)
        obtain ⟨alt,at_⟩ := h.seated i seat
        unfold Cover.offered at offer
        rw [at_,bind_ok] at offer
        have none_ := silent h.sound.ready (h.good i alt at_) offer (by
          rw [alloc.vec.Vec.is_empty] at is
          simpa using Result.ok_injective is)
        refine h.added (seats.mem seat) (h.rule i alt n (seats.mem seat) at_ ?_) write
        intro b mem m has
        rw [← h.sound.same] at has
        rcases has with ⟨_,has⟩ | ⟨no,_⟩
        · exact none_ b mem m ((public_iff h.sound.ready.offered).mp has)
        · cases no

private theorem Ruled.parents (seats : Seats s) : ∀ o f c b, Ruled g s W cover f →
    Returns (fun p => Ruled g s W cover p.2.1) (Cover.rule_out_loop o cover g s f n c b) := by
  apply Cover.rule_out_loop.fixpoint_induct cover g s n
    (motive := fun loop => ∀ o f c b, Ruled g s W cover f →
      Returns (fun p => Ruled g s W cover p.2.1) (loop o f c b))
  · frame_admissible
  intro loop ih o f c b h p run
  dsimp only at run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some i =>
    obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact ih _ _ _ _ (h.excluded seats step) _ run

set_option maxHeartbeats 1300000 in
private theorem edged {n : graph.Node} (run : Cover.edge cover g s f i n c = .ok (flag,x,d)) :
    Calm f x ∧ x.summaries = f.summaries := by
  unfold Cover.edge at run
  obtain ⟨e,_,run⟩ := returned run
  generalize e.term = term at run
  cases term <;> try (cases Result.ok_injective run; exact ⟨.refl f,rfl⟩)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,mark,run⟩ := returned run
  have first : Calm f y ∧ y.summaries = f.summaries := by
    split at mark
    · cases Result.ok_injective mark; exact ⟨.refl f,rfl⟩
    obtain ⟨_,_,mark⟩ := returned mark
    split at mark
    · cases Result.ok_injective mark; exact ⟨.refl f,rfl⟩
    obtain ⟨_,_,mark⟩ := returned mark
    split at mark
    · cases Result.ok_injective mark; exact ⟨.refl f,rfl⟩
    obtain ⟨⟨_,_⟩,write,mark⟩ := returned mark
    cases Result.ok_injective mark
    exact ⟨(Calm.refl f).write write _ rfl rfl,by rw [(at_read write).2]⟩
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact first
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨first.1.write write _ rfl rfl,by rw [(at_read write).2]; exact first.2⟩
  cases Result.ok_injective run
  exact first

set_option maxHeartbeats 2300000 in
private theorem Ruled.occurrences (seats : Seats s) (formation : Bool) :
    ∀ f m b k, Ruled g s W cover f →
      Returns (fun p => Ruled g s W cover p.2.1)
        (Cover.apply_loop cover g s f i m formation b k) := by
  apply Cover.apply_loop.fixpoint_induct cover g s i formation
    (motive := fun loop => ∀ f m b k, Ruled g s W cover f →
      Returns (fun p => Ruled g s W cover p.2.1) (loop f m b k))
  · frame_admissible
  intro loop ih x m b k h p run
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨e,_,run⟩ := returned run
    obtain ⟨⟨y,_,_,_⟩,read,run⟩ := returned run
    have hy : Ruled g s W cover y := by
      generalize e.term = term at read
      cases term <;> try (cases Result.ok_injective read; exact h)
      obtain ⟨⟨_,_⟩,_,read⟩ := returned read
      obtain ⟨⟨_,_,_⟩,look,read⟩ := returned read
      cases Result.ok_injective read
      split at look
      · obtain ⟨⟨_,_,_⟩,rule,look⟩ := returned look
        obtain ⟨_,_,look⟩ := returned look
        cases Result.ok_injective look
        exact Ruled.parents seats _ _ _ _ h _ rule
      cases Result.ok_injective look; exact h
    obtain ⟨⟨z,_,_⟩,step,run⟩ := returned run
    have hz : Ruled g s W cover z := by
      split at step
      case isFalse => cases Result.ok_injective step; exact hy
      obtain ⟨_,_,step⟩ := returned step
      split at step
      case isFalse => cases Result.ok_injective step; exact hy
      obtain ⟨_,_,step⟩ := returned step
      split at step
      case isFalse => cases Result.ok_injective step; exact hy
      obtain ⟨⟨_,_,_⟩,edge,step⟩ := returned step
      obtain ⟨_,_,step⟩ := returned step
      cases Result.ok_injective step
      obtain ⟨calm,sums⟩ := edged edge
      exact hy.still sums (hy.sound.calm calm)
    obtain ⟨⟨ok,_⟩,_,run⟩ := returned run
    cases ok with
    | false => cases Result.ok_injective run; exact hz
    | true => exact ih _ _ _ _ hz _ run

private theorem Ruled.levels (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (seats : Seats ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩) (formation : Bool) :
    ∀ it f m b, Ruled g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W cover f →
      Returns (fun p => Ruled g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W cover p.2.1)
        (observe_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 f m formation cover b) := by
  apply observe_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 formation cover
    (motive := fun loop => ∀ it f m b, Ruled g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W cover f →
      Returns (fun p => Ruled g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W cover p.2.1)
        (loop it f m b))
  · frame_admissible
  intro loop ih it x m b h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨⟨ok,_,_⟩,step,run⟩ := returned run
    have next := Ruled.occurrences seats formation _ _ _ _ h _ step
    cases ok <;> exact ih j _ _ _ next _ run

/-- One observation keeps the invariant of the solver. -/
theorem Stage.observed (h : Stage g s W f) (seats : Seats s) {formation : Bool}
    (run : observe g s f m formation = .ok (flag,x,u)) : Stage g s W x := by
  rw [observe] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  dsimp only at run
  split at run
  · cases Result.ok_injective run; exact h
  obtain ⟨cover,begun,run⟩ := returned run
  obtain ⟨⟨cover1,m1⟩,close,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  next clear =>
    obtain ⟨_,_,run⟩ := returned run
    have clean : m1.failure = none := by
      cases eq : m1.failure <;> simp_all
    have shut := closed_cover seats h.sound.ready.properties h.sound.ready.offered
      (fun b a read pending =>
        ⟨(h.sound.bare b a read pending).1,(h.sound.bare b a read pending).2.1⟩) begun close clean
    have first : Ruled g s W cover1 f := ⟨h.sound,fun b alt at_ => (shut.opens b alt at_).1,
      shut.seated,fun i alt n mem at_ none_ =>
        shut.covered h.sound.same h.sound.opened mem at_ none_⟩
    exact {h with sound := (Ruled.levels _ _ _ _ _ _ _ _ _ _ _ _ _ seats formation
      _ _ _ _ first _ run).sound}
  · cases Result.ok_injective run
    exact h

end RustM4.Configured.SourceAnswering
