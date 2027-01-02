import Proofs.M4.SourceReplayingSettle
import Proofs.M4.SourceRoundsTables
import Proofs.M4.SourceRoundsClassify

/-! The groups of one operation. A recursive group is sealed after its rounds. Each group pays for
its members, and this leaves room in the tables for the lists that sealing makes. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceScheduledRewriting (Titled)

/-- What sealing a settled group does. `D` holds for the directory of first captures and for the
recorded cycles between two groups. -/
structure Sealing (o : graph.Graph) (t : overlay.Map) (y : signature.System) (cs : alloc.vec.Vec Bool)
    (M N H P E B : Nat) (ns : List Nat) (D : graph.Graph → budget.Meter → signature.origins.Directory →
      alloc.vec.Vec signature.origins.Cycle → Prop) : Prop where
  later : ∀ g h m u d v, D g m d v → Adds g h → Later m u → D h u d v
  seals : ∀ p g m z e (ks : Slice signature.Key), m.failure = none →
    Standing o y cs M N H P E B ns p g m (z+1) (e + ks.val.length) → D g m p.first p.cycles →
    (∀ k ∈ ks.val, k.val < y.equations.val.length) → ks.val.Nodup →
    (∀ k ∈ ks.val, Ready t g y cs (Has p.lists.views) k ∧ Shows p (fun a => Joint g N H a.patterns) k) →
    katlang_kernel.signature.replay.Replay.seal p g t y ks m ⦃ q h u => Standing o y cs M N H P E B ns q h u z e ∧
      D h u q.first q.cycles ∧ Adds g h ∧ Later m u ⦄

variable {o g h a b : graph.Graph} {L M N H P E n c d B z e : Nat} {ns : List Nat} {S V W : catalog.Key → Prop} {l : graph.Patterns}
  {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop} {cs : alloc.vec.Vec Bool}
  {p q : signature.replay.Replay} {y : signature.System} {m u : budget.Meter} {k : signature.Key}
  {D : graph.Graph → budget.Meter → signature.origins.Directory → alloc.vec.Vec signature.origins.Cycle → Prop}

theorem Standing.less (stand : Standing o y cs M N H P E B ns p g m c d) (few : z ≤ c) (small : e ≤ d) :
    Standing o y cs M N H P E B ns p g m z e := by
  obtain ⟨K,n,wide,list,same,room⟩ := stand.tables
  exact ⟨stand.adds,stand.home,stand.cells,stand.classes,stand.lists,fun clear => by have := stand.clean clear; omega,
    ⟨K,n,wide,list,same,by omega⟩,stand.limit,stand.neat⟩

/-- Paid work leaves room for as many table entries. -/
theorem Standing.paid (stand : Standing o y cs M N H P E B ns p g m z e) (more : Later m u)
    (work : u.work.val = m.work.val + c) (most : c ≠ 0 → u.work.val ≤ m.max_work.val) :
    Standing o y cs M N H P E B ns p g u z (e + c) := by
  have next := stand.later more
  obtain ⟨K,n,wide,list,same,room⟩ := stand.tables
  refine ⟨next.adds,next.home,next.cells,next.classes,next.lists,next.clean,
    ⟨K,n,wide,list,fun clear => same (more.clean clear),?_⟩,next.limit,next.neat⟩
  rw [more.max_work]
  by_cases none' : c = 0
  · omega
  · have := most none'
    omega

private theorem closing_loop {closed : signature.Answer} (good : Shelved g closed) (brief : Brief g B closed.patterns) :
    ∀ (ks : List signature.Key) (it : core.slice.iter.Iter signature.Key) (p : signature.replay.Replay), Rest it ks →
      Standing o y cs M N H P E B ns p g m z e →
      signature.replay.Replay.group_loop it p closed ⦃ q => Standing o y cs M N H P E B ns q g m z e ∧
        q = {p with cells := q.cells} ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it p rest stand
    rw [signature.replay.Replay.group_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨stand,rfl⟩
  | cons k ks ih =>
    intro it p rest stand
    obtain ⟨j,next,rest'⟩ := more rest
    rw [signature.replay.Replay.group_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with put_runs stand.cells k good as ⟨q,cells,put⟩
    refine WP.spec_mono (ih j q rest' (stand.stored cells put.frame fun clear a hit =>
      (put.all a hit).elim (stand.neat clear a) fun eq => eq ▸ brief)) ?_
    rintro r ⟨last,frame⟩
    exact ⟨last,by rw [frame,put.frame]⟩

private theorem lifting_loop (cells : Celled g y p) : ∀ (ks : List signature.Key) (it : core.slice.iter.Iter signature.Key)
    (b : Bool), Rest it ks → (∀ k ∈ ks, k.val < y.equations.val.length) →
      signature.replay.Replay.lifting_loop it p b ⦃ _ => True ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it b rest _
    rw [signature.replay.Replay.lifting_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons k ks ih =>
    intro it b rest low
    obtain ⟨j,next,rest'⟩ := more rest
    rw [signature.replay.Replay.lifting_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with cell_runs cells (low k List.mem_cons_self) as ⟨a,_,_⟩
    split <;> exact ih j _ rest' fun k mem => low k (List.mem_cons_of_mem _ mem)

theorem lifting_runs (cells : Celled g y p) (ks : Slice signature.Key) (low : ∀ k ∈ ks.val, k.val < y.equations.val.length) :
    signature.replay.Replay.lifting p ks ⦃ _ => True ⦄ := by
  unfold signature.replay.Replay.lifting
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact lifting_loop cells ks.val _ false (rest_start ks) low

/-- One group ends, settled or at a limit. -/
theorem group_runs (world : World o s f t R) (titled : Titled t o) (fit : Fit o y) (scale : Scale o y L M N H P E B)
    (sealing : Sealing o t y cs M N H P E B ns D) (ks : Slice signature.Key)
    (stand : Standing o y cs M N H P E B ns p g m (z+1) (e + ks.val.length)) (keep : D g m p.first p.cycles)
    (low : ∀ k ∈ ks.val, k.val < y.equations.val.length) (once : ks.val.Nodup) :
    katlang_kernel.signature.replay.Replay.group p g s t y ks m ⦃ q h u => Standing o y cs M N H P E B ns q h u z e ∧
      D h u q.first q.cycles ∧ Adds g h ∧ Later m u ⦄ := by
  have far := scale.walk
  have wide := scale.wide
  have small := scale.brief
  have first : (0#usize).val < o.patterns.val.length := scale.first
  unfold katlang_kernel.signature.replay.Replay.group
  refine WP.spec_bind (answered (l := 0#usize) (lt_of_lt_of_le first stand.adds.count)) ?_
  rintro closed ⟨j1,j2⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  have here : (0#usize).val < g.patterns.val.length := lt_of_lt_of_le first stand.adds.count
  refine WP.spec_bind (closing_loop (closed := closed) ⟨by rw [j1]; exact here,by rw [j2]; exact here⟩
    (by rw [j2]; exact (scale.old _ first).adds first scale.shelf stand.adds) ks.val _ p (rest_start ks) stand) ?_
  rintro p1 ⟨stand1,frame1⟩
  refine WP.spec_bind (step_runs world titled fit scale stand1 ks low) ?_
  rintro ⟨gate,p2,g1,m1⟩ ⟨stand2,went2,good2,known⟩
  simp only [uncurry_apply_pair] at stand2 went2 good2 known ⊢
  have d : (alloc.vec.Vec.deref gate).val = gate.val := Slice.from_val _ _
  refine WP.spec_bind (store_runs (t := t) stand2 (by omega) ks low (by rw [d]; exact good2) (fun clear => ?_)) ?_
  · have cap := stand2.clean clear
    rw [d]
    exact fun a hit => ((known clear).1 a hit).brief (by omega)
  rintro ⟨c,p3⟩ ⟨stand3,went3,_,_,_⟩
  simp only [uncurry_apply_pair] at stand3 went3 ⊢
  have keep3 : D g1 m1 p3.first p3.cycles := by
    rw [went3.first,went3.cycles,went2.first,went2.cycles,frame1]
    exact sealing.later _ _ _ _ _ _ keep went2.adds went2.later
  have leave : Standing o y cs M N H P E B ns p3 g1 m1 z e ∧ D g1 m1 p3.first p3.cycles ∧ Adds g g1 ∧ Later m m1 :=
    ⟨stand3.less (Nat.le_succ z) (Nat.le_add_right e _),keep3,went2.adds,went2.later⟩
  refine WP.spec_bind (SourceRounds.internal_read_runs (fit.adds stand3.adds) low _) ?_
  intro b _
  split
  · refine WP.spec_bind (lifting_runs stand3.cells ks low) ?_
    intro b1 _
    split
    · refine WP.spec_bind (settle_runs world titled fit scale stand3 ks low) ?_
      rintro ⟨p4,g2,m2⟩ ⟨stand4,went4,known4⟩
      simp only [uncurry_apply_pair] at stand4 went4 known4 ⊢
      have keep4 : D g2 m2 p4.first p4.cycles := by
        rw [went4.first,went4.cycles]
        exact sealing.later _ _ _ _ _ _ keep3 went4.adds went4.later
      have adds4 := went2.adds.trans went4.adds
      have later4 := went2.later.trans went4.later
      by_cases clear : m2.failure = none
      · rw [ite_eq_left ((clean_iff _).mpr clear)]
        refine WP.spec_mono (sealing.seals p4 g2 m2 z e ks clear stand4 keep4 low once (known4 clear)) ?_
        rintro ⟨q,h,u⟩ ⟨last,keep5,adds5,later5⟩
        exact ⟨last,keep5,adds4.trans adds5,later4.trans later5⟩
      · rw [ite_eq_right fun yes => clear ((clean_iff _).mp yes)]
        exact returns rfl ⟨stand4.less (Nat.le_succ z) (Nat.le_add_right e _),keep4,adds4,later4⟩
    · exact returns rfl leave
  · exact returns rfl leave

private theorem unit_loop (world : World o s f t R) (titled : Titled t o) (fit : Fit o y) (scale : Scale o y L M N H P E B)
    (sealing : Sealing o t y cs M N H P E B ns D) : ∀ (gs : List (alloc.vec.Vec signature.Key))
    (it : core.slice.iter.Iter (alloc.vec.Vec signature.Key)) (p : signature.replay.Replay) (g : graph.Graph)
    (m : budget.Meter), Rest it gs → (∀ v ∈ gs, v.val.Nodup ∧ ∀ k ∈ v.val, k.val < y.equations.val.length) →
    Standing o y cs M N H P E B ns p g m (z + gs.length) 0 → D g m p.first p.cycles →
    katlang_kernel.signature.replay.Replay.unit_loop it p g s t y m ⦃ q h u => Standing o y cs M N H P E B ns q h u z 0 ∧
      D h u q.first q.cycles ∧ Adds g h ∧ Later m u ⦄ := by
  intro gs
  induction gs with
  | nil =>
    intro it p g m rest _ stand keep
    rw [katlang_kernel.signature.replay.Replay.unit_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨stand,keep,.refl g,.refl m⟩
  | cons v gs ih =>
    intro it p g m rest all stand keep
    obtain ⟨j,next,rest'⟩ := more rest
    have later : ∀ v ∈ gs, v.val.Nodup ∧ ∀ k ∈ v.val, k.val < y.equations.val.length :=
      fun v mem => all v (List.mem_cons_of_mem _ mem)
    obtain ⟨once,low⟩ := all v List.mem_cons_self
    rw [katlang_kernel.signature.replay.Replay.unit_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with spend_runs as ⟨b,m1,later1,paid,_⟩
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      refine WP.spec_mono (ih j p g m1 rest' later ((stand.later later1).less (by simp) le_rfl)
        (sealing.later _ _ _ _ _ _ keep (.refl g) later1)) ?_
      rintro ⟨q,h,u⟩ ⟨last,keep2,adds2,later2⟩
      exact ⟨last,keep2,adds2,later1.trans later2⟩
    · simp only [ite_true]
      obtain ⟨_,work,most⟩ := paid rfl
      have d : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
      have size : (alloc.vec.Vec.len v).val = v.val.length := by simp
      rw [size] at work most
      refine WP.spec_bind (group_runs (z := z + gs.length) (e := 0) world titled fit scale sealing (alloc.vec.Vec.deref v)
        (by rw [d]; exact (stand.paid later1 work most).less (by simp) le_rfl)
        (sealing.later _ _ _ _ _ _ keep (.refl g) later1) (by rw [d]; exact low) (by rw [d]; exact once)) ?_
      rintro ⟨p1,g1,m2⟩ ⟨stand1,keep1,adds1,later2⟩
      simp only [uncurry_apply_pair] at stand1 keep1 adds1 later2 ⊢
      refine WP.spec_mono (ih j p1 g1 m2 rest' later stand1 keep1) ?_
      rintro ⟨q,h,u⟩ ⟨last,keep3,adds3,later3⟩
      exact ⟨last,keep3,adds1.trans adds3,(later1.trans later2).trans later3⟩

/-- The groups of one unit. Each of its equations leaves room for one more list. -/
theorem unit_runs (world : World o s f t R) (titled : Titled t o) (fit : Fit o y) (scale : Scale o y L M N H P E B)
    (sealing : Sealing o t y cs M N H P E B ns D) (ks : Slice signature.Key)
    (stand : Standing o y cs M N H P E B ns p g m (z + ks.val.length) 0) (keep : D g m p.first p.cycles)
    (low : ∀ k ∈ ks.val, k.val < y.equations.val.length) (once : ks.val.Nodup) :
    katlang_kernel.signature.replay.Replay.unit p g s t y ks m ⦃ q h u => Standing o y cs M N H P E B ns q h u z 0 ∧
      D h u q.first q.cycles ∧ Adds g h ∧ Later m u ⦄ := by
  have reads := scale.reads
  have few := scale.few
  unfold katlang_kernel.signature.replay.Replay.unit
  step with domain_runs ks once low (by omega) as ⟨d,dom,keys,_⟩
  have count := SourceRounds.domain_few dom
  step with groups_runs (fit.adds stand.adds) dom (by omega) (by omega) as ⟨part,parted⟩
  simp only [core.slice.Slice.iter,bind_ok]
  have e : (alloc.vec.Vec.deref part.groups).val = part.groups.val := Slice.from_val _ _
  have size := parted.few
  have apart := parted.once dom.once
  refine unit_loop world titled fit scale sealing (alloc.vec.Vec.deref part.groups).val _ p g m (rest_start _) ?_ ?_ keep
  · rw [e]
    intro v mem
    exact ⟨(List.nodup_flatten.mp apart).1 _ (List.mem_map_of_mem mem),fun k hit => dom.low k (parted.member mem k hit)⟩
  · rw [e]
    exact stand.less (by rw [← keys]; omega) le_rfl

end RustM4.Configured.SourceReplaying
