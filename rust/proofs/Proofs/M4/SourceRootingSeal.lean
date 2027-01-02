import Proofs.M4.SourceRootingCopies

/-! A settled group is sealed. Its members take their new parameters one by one. Each changed member adds one list to
the table of contents, and the copied lists are paid for. -/

namespace RustM4.Configured.SourceRooting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceReplaying

variable {o g h : graph.Graph} {ns : List Nat} {m u : budget.Meter} {n A L M N H P E B z e : Nat} {t : overlay.Map}
  {y : signature.System} {cs : alloc.vec.Vec Bool} {p : signature.replay.Replay}

/-- A replay whose tables hold only bounded lists, also after a failure. -/
private structure Sealed (o : graph.Graph) (y : signature.System) (cs : alloc.vec.Vec Bool) (M N H P E B : Nat) (ns : List Nat)
    (p : signature.replay.Replay) (g : graph.Graph) (m : budget.Meter) (z e : Nat) : Prop where
  stand : Standing o y cs M N H P E B ns p g m z e
  list : ∃ n, Listing g N H (fun _ => False) p.lists n ∧ n + 7 * (m.max_work.val - m.work.val) + e ≤ E

private theorem Sealed.less (x : Sealed o y cs M N H P E B ns p g m z n) (small : e ≤ n) : Sealed o y cs M N H P E B ns p g m z e := by
  obtain ⟨k,list,room⟩ := x.list
  exact ⟨x.stand.less le_rfl small,k,list,by omega⟩

/-- The directory and the cycles are no part of what a replay keeps. -/
private theorem standing_kept (stand : Standing o y cs M N H P E B ns p g m z e) (d : signature.origins.Directory)
    (v : alloc.vec.Vec signature.origins.Cycle) :
    Standing o y cs M N H P E B ns {p with first := d,cycles := v} g m z e :=
  ⟨stand.adds,stand.home,⟨stand.cells.count,stand.cells.stored⟩,stand.classes,stand.lists,stand.clean,stand.tables,
    stand.limit,stand.neat⟩

private theorem members_loop (scale : Scale o y L M N H P E B) {changes : alloc.vec.Vec (scope.Index graph.Pattern)}
    (all : ∀ i ∈ changes.val, Changed ns n i) :
    ∀ (ks : List signature.Key) (it : Cursor signature.Key) (p : signature.replay.Replay) (g : graph.Graph)
      (m : budget.Meter), Rest it.iter ks → it.count.val + ks.length ≤ Usize.max →
      (∀ k ∈ ks, k.val < y.equations.val.length) → Sealed o y cs M N H P E B ns p g m z (e + ks.length) →
      (∀ k ∈ ks, Shows p (fun a => Joint g N H a.patterns) k) →
      katlang_kernel.signature.replay.Replay.seal_loop1 it p g m changes ⦃ q h u => Standing o y cs M N H P E B ns q h u z e ∧
        q.first = p.first ∧ q.cycles = p.cycles ∧ Adds g h ∧ Later m u ⦄ := by
  have far := scale.walk
  have wide := scale.wide
  have table := scale.table
  have brief := scale.brief
  intro ks
  induction ks with
  | nil =>
    intro it p g m rest _ _ x _
    rw [katlang_kernel.signature.replay.Replay.seal_loop1.eq_def,last rest,bind_ok]
    exact returns rfl ⟨by simpa using x.stand,rfl,rfl,.refl g,.refl m⟩
  | cons k ks ih =>
    intro it p g m rest room low x shows
    simp only [List.length_cons] at room x
    obtain ⟨j,next,rest',count⟩ := advance rest (by simpa using room)
    have later : ∀ k ∈ ks, k.val < y.equations.val.length := fun k mem => low k (List.mem_cons_of_mem _ mem)
    have skip : katlang_kernel.signature.replay.Replay.seal_loop1 j p g m changes ⦃ q h u =>
        Standing o y cs M N H P E B ns q h u z e ∧ q.first = p.first ∧ q.cycles = p.cycles ∧ Adds g h ∧ Later m u ⦄ :=
      ih j p g m rest' (by omega) later (x.less (by omega)) fun k mem => shows k (List.mem_cons_of_mem _ mem)
    rw [katlang_kernel.signature.replay.Replay.seal_loop1.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,deref_val,fetch,bind_ok]
    cases read : changes.val[it.count.val]? with
    | none => exact skip
    | some change =>
      simp only [scope.Index.len,bind_ok]
      split
      swap
      · exact skip
      have stand := x.stand
      obtain ⟨n1,list,entries⟩ := x.list
      have bodies : g.bodies.val.length = o.bodies.val.length := by rw [stand.adds.program]
      refine WP.spec_bind (cell_runs stand.cells (low k List.mem_cons_self)) ?_
      rintro a ⟨here,shelved⟩
      have joint := shows k List.mem_cons_self a here
      refine WP.spec_bind (source_lists_replaced (P := P) (L := 4 * (P + g.bodies.val.length) + 10) (z := z) stand.home
        (by omega) (by omega) (by omega) stand.lists stand.clean (all change (List.mem_of_getElem? read)) shelved.2) ?_
      rintro ⟨c,g1,m1⟩ made
      change Replaced g M N P _ z ns m a.patterns c g1 m1 at made
      simp only [uncurry_apply_pair]
      have bodies1 : g1.bodies.val.length = g.bodies.val.length := by rw [made.adds.program]
      have work := made.later.work
      have joint1 := made.copied.joint (joint.adds stand.home.shelf made.adds)
      obtain ⟨v1,read1⟩ : ∃ v, g1.patterns.val[c.val]? = some v := ⟨_,List.getElem?_eq_getElem joint1.here⟩
      refine WP.spec_bind (flat_runs (list.adds stand.home.shelf made.adds) made.home.shelf (by omega) read1 joint1 (by omega)) ?_
      rintro ⟨p1,l1⟩ ⟨list1,w,read2,alike⟩
      simp only [uncurry_apply_pair] at list1 read2 alike ⊢
      have joint2 : Joint g1 N H p1 := joint1.alike made.home.shelf read1 read2 alike
      have cells : Celled g1 y {p with lists := l1} := ⟨stand.cells.count,fun a mem => (stand.cells.stored a mem).adds made.adds⟩
      refine WP.spec_bind (SourceReplaying.put_runs cells k (x := {a with patterns := p1}) ⟨(shelved.adds made.adds).1,joint2.here⟩) ?_
      rintro q ⟨cells1,put⟩
      have lists1 : q.lists = l1 := by rw [put.frame]
      have entries1 : (n1 + 1 : Nat) + 7 * (m1.max_work.val - m1.work.val) + (e + ks.length) ≤ E := by
        rw [made.later.max_work]
        omega
      have stand1 : Standing o y cs M N H P E B ns q g1 m1 z (e + ks.length) := by
        refine ⟨stand.adds.trans made.adds,made.home,cells1,by rw [put.frame]; exact stand.classes,
          by rw [bodies1]; exact made.lists,made.clean,⟨H,n1+1,le_rfl,by rw [lists1]; exact list1,fun _ => rfl,entries1⟩,
          by rw [made.later.max_storage]; exact stand.limit,fun clear a mem => ?_⟩
        have cap := made.clean clear
        rcases put.all a mem with old | rfl
        · exact (stand.neat (made.later.clean clear) a old).adds (stand.cells.stored a old).2 stand.home.shelf made.adds
        · exact joint2.brief (by omega)
      refine WP.spec_mono (ih j q g1 m1 rest' (by omega) later ⟨stand1,n1+1,by rw [lists1]; exact list1,entries1⟩ fun i mem => ?_) ?_
      · refine (put.shows (fun a => Joint g1 N H a.patterns) joint2).2 i fun b hit => ?_
        exact (shows i (List.mem_cons_of_mem _ mem) b hit).adds stand.home.shelf made.adds
      · rintro ⟨r,h,u⟩ ⟨a,b,c,d,e⟩
        exact ⟨a,b.trans (by rw [put.frame]),c.trans (by rw [put.frame]),made.adds.trans d,made.later.trans e⟩

/-- **Sealing keeps the directory and the cycles.** `A` bounds the recorded cycles together with the work that is left. -/
theorem source_groups_sealed (fit : Fit o y) (scale : Scale o y L M N H P E B) (most : A < Usize.max) :
    Sealing o t y cs M N H P E B ns (Rooted A ns) where
  later _ _ _ _ _ _ keep adds more := keep.later adds more
  seals := by
    intro p g m z e ks clear stand keep low once known
    have far := scale.walk
    have wide := scale.wide
    have fits := fit.adds stand.adds
    have bodies : g.bodies.val.length = o.bodies.val.length := by rw [stand.adds.program]
    have lists := stand.lists
    have limit := stand.limit
    obtain ⟨K,n,_,list,same,entries⟩ := stand.tables
    cases same clear
    unfold katlang_kernel.signature.replay.Replay.seal
    refine WP.spec_bind (woven_new g m ns) ?_
    intro c w
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    refine WP.spec_bind (source_members_added fits stand.home.shelf (by omega) (by omega) list stand.cells ks low
      (fun k mem => by rw [stand.classes]; exact (known k mem).1) keep.survey w) ?_
    rintro ⟨q,g1,m1,c1⟩ ⟨rfl,frame,survey,w1,later1⟩
    simp only [uncurry_apply_pair] at frame survey w1 later1 ⊢
    have kept := keep.later (.refl _) later1
    have keep1 : Rooted A ns g1 m1 q.first q.cycles := by
      rw [show q.cycles = p.cycles by rw [frame]]
      exact ⟨survey,kept.roots,kept.count,kept.clean⟩
    have stand1 : Standing o y cs M N H P E B ns q g1 m1 (z+1) (e + ks.val.length) := by
      rw [frame]
      exact standing_kept (stand.later later1) q.first p.cycles
    have leave : ∀ {v : alloc.vec.Vec signature.origins.Cycle} {m2 : budget.Meter}, Later m1 m2 → Rooted A ns g1 m2 q.first v →
        ok (({q with cycles := v} : signature.replay.Replay),g1,m2) ⦃ q h u => Standing o y cs M N H P E B ns q h u z e ∧
          Rooted A ns h u q.first q.cycles ∧ Adds g1 h ∧ Later m u ⦄ := fun more good =>
      returns rfl ⟨standing_kept ((stand1.later more).less (Nat.le_succ z) (Nat.le_add_right e _)) q.first _,good,.refl g1,
        later1.trans more⟩
    have names := stand.home.names
    obtain ⟨b,run⟩ : ∃ b, signature.origins.Component.is_empty c1 = .ok b := ⟨_,rfl⟩
    rw [run,bind_ok]
    split
    · exact leave (.refl m1) keep1
    split
    · exact leave (.refl m1) keep1
    refine WP.spec_bind (source_providers_linked fits names survey w1) ?_
    rintro ⟨c2,m2⟩ ⟨w2,_,later2⟩
    simp only [uncurry_apply_pair] at w2 later2 ⊢
    have small : m2.max_storage.val < Usize.max := by rw [later2.max_storage,later1.max_storage]; omega
    refine WP.spec_bind (source_origins_derived names most small w2 (keep1.later (.refl _) later2)) ?_
    rintro ⟨c3,v,m3⟩ ⟨w3,keep3,later3⟩
    simp only [uncurry_apply_pair] at w3 keep3 later3 ⊢
    have later13 := later2.trans later3
    split
    swap
    · exact leave later13 keep3
    rename_i clean
    have clear3 := (clean_iff _).mp clean
    have stand3 := stand1.later later13
    have cap := stand3.clean clear3
    have paid := w3.most
    have top : c3.nodes.val.length < Usize.max := by
      rw [later3.max_storage] at paid
      omega
    refine WP.spec_bind (source_origins_changed stand.home w3 (by omega) top ks) ?_
    rintro ⟨changes,g2⟩ ⟨adds,home,grown,_,all⟩
    simp only [uncurry_apply_pair,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at adds home grown all ⊢
    have later := later1.trans later13
    have bodies2 : g2.bodies.val.length = g1.bodies.val.length := by rw [adds.program]
    have work := later.work
    have lists2 : q.lists = p.lists := by rw [frame]
    have cells2 : q.cells = p.cells := by rw [frame]
    have list2 := list.adds stand.home.shelf adds
    have entries2 : n + 7 * (m3.max_work.val - m3.work.val) + (e + ks.val.length) ≤ E := by
      rw [later.max_work]
      omega
    have stand4 : Standing o y cs M N H P E B ns {q with cycles := v} g2 m3 z (e + ks.val.length) := by
      refine ⟨stand.adds.trans adds,home,⟨stand1.cells.count,fun a mem => (stand1.cells.stored a mem).adds adds⟩,stand1.classes,
        by omega,fun _ => by omega,⟨H,n,le_rfl,?_,fun _ => rfl,entries2⟩,stand3.limit,fun _ a mem => ?_⟩
      · simp only [lists2]; exact list2
      · exact (stand3.neat clear3 a mem).adds (stand1.cells.stored a mem).2 stand.home.shelf adds
    refine WP.spec_mono (members_loop scale all ks.val _ {q with cycles := v} g2 m3 (rest_start ks) (by simp) low
      ⟨stand4,n,by simp only [lists2]; exact list2,entries2⟩ fun k mem a hit => ?_) ?_
    · simp only [cells2] at hit
      exact ((known k mem).2 a hit).adds stand.home.shelf adds
    · rintro ⟨r,h,u⟩ ⟨a,b,c,d,e⟩
      refine ⟨a,?_,adds.trans d,later.trans e⟩
      rw [b,c]
      exact (keep3.later adds (.refl m3)).later d e

end RustM4.Configured.SourceRooting
