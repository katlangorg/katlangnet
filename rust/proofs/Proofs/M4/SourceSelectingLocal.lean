import Proofs.M4.SourceSelectingSearch

/-! The choice of one component. Every step keeps the tables, stores only
known lists and adds a counted number of refusals. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceRounds

variable {g h k : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {y : signature.System} {M N P n i : Nat} {r q z : signature.rounds.Reading}
  {m u v : budget.Meter} {c d e : signature.Selection} {p : signature.components.Partition}
  {xs ks : List Key}

/-- A refusal names equations of the system, and no more of them than there are. -/
def Named (y : signature.System) (x : signature.Refusal) : Prop :=
  (∀ k ∈ x.equations.val ++ x.links.val, k.val < y.equations.val.length) ∧
    x.equations.val.length ≤ y.equations.val.length

/-- Some choices of a unit: new lists, new answers and at most `n` new refusals. -/
structure Turned (M N P : Nat) (g : graph.Graph) (c : signature.Selection) (m : budget.Meter) (n : Nat)
    (d : signature.Selection) (h : graph.Graph) (q : signature.rounds.Reading) (u : budget.Meter) : Prop where
  solved : Solved M N P c.system g m h q u
  frame : d = {c with answers := d.answers, refusals := d.refusals}
  size : d.answers.val.length = c.answers.val.length
  stored : Stocked g c.answers.val → Stocked h d.answers.val
  few : d.refusals.val.length ≤ c.refusals.val.length + n
  named : (∀ x ∈ c.refusals.val, Named c.system x) → ∀ x ∈ d.refusals.val, Named c.system x

theorem Turned.system (a : Turned M N P g c m n d h q u) : d.system = c.system := by rw [a.frame]

theorem Turned.trans (a : Turned M N P g c m n d h q u) (b : Turned M N P h d u i e k z v) :
    Turned M N P g c m (n + i) e k z v := by
  have same := a.system
  refine ⟨a.solved.trans (same ▸ b.solved),?_,b.size.trans a.size,fun ok => b.stored (a.stored ok),?_,
    fun ok x mem => ?_⟩
  · rw [b.frame,a.frame]
  · have := a.few
    have := b.few
    omega
  · have := b.named (fun x mem => same ▸ a.named ok x mem) x mem
    rwa [same] at this

theorem Turned.more {j : Nat} (a : Turned M N P g c m n d h q u) (le : n ≤ j) : Turned M N P g c m j d h q u :=
  ⟨a.solved,a.frame,a.size,a.stored,by have := a.few; omega,a.named⟩

/-- Only the search ran. -/
theorem Turned.searched (a : Solved M N P c.system g m h q u) : Turned M N P g c m 0 c h q u :=
  ⟨a,rfl,rfl,fun ok => ok.adds a.adds,by simp,fun ok => ok⟩

theorem append_loop_runs : ∀ (ks : List Key) (it : Iter Key) (v : alloc.vec.Vec Key), Rest it ks →
    v.val.length + ks.length ≤ Usize.max → signature.select.append_loop it v ⦃ w => w.val = v.val ++ ks ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it v rest room
    rw [signature.select.append_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl (by simp)
  | cons k ks ih =>
    intro it v rest room
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room
    rw [signature.select.append_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨w,push,grown⟩ := RustM2.push v k (by omega)
    rw [push,bind_ok]
    refine WP.spec_mono (ih it' w rest' (by rw [grown]; simp; omega)) ?_
    intro z eq
    rw [eq,grown]
    simp

theorem append_runs (v : alloc.vec.Vec Key) (ks : Slice Key) (room : v.val.length + ks.val.length ≤ Usize.max) :
    signature.select.append v ks ⦃ w => w.val = v.val ++ ks.val ⦄ := by
  unfold signature.select.append
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact append_loop_runs ks.val ⟨ks,0⟩ v (rest_start ks) room

theorem copy_runs (ks : Slice Key) : signature.select.copy ks ⦃ w => w.val = ks.val ⦄ := by
  unfold signature.select.copy
  refine WP.spec_mono (append_runs _ ks (by simp)) ?_
  intro w eq
  simpa using eq

/-- The keys of the first components of a list. -/
private theorem union_loop_runs (until' : Usize) (total : (joined p.groups.val).length ≤ Usize.max) :
    ∀ (ys : List Usize) (it : Cursor Usize) (v : alloc.vec.Vec Key) (i : Nat), Rest it.iter ys →
      it.count.val + ys.length ≤ Usize.max → (ys.map UScalar.val).Pairwise (· < ·) →
      (∀ y ∈ ys, i ≤ y.val) → v.val.Sublist (joined (p.groups.val.take i)) →
      signature.select.union_loop it p until' v ⦃ w => w.val.Sublist (joined p.groups.val) ⦄ := by
  intro ys
  induction ys with
  | nil =>
    intro it v i rest count up above sub
    rw [signature.select.union_loop.eq_def,last rest,bind_ok]
    refine returns rfl (sub.trans ?_)
    unfold joined
    exact ((List.take_sublist i _).map _).flatten
  | cons y ys ih =>
    intro it v i rest count up above sub
    obtain ⟨it',next,rest',step⟩ := advance rest count
    simp only [List.length_cons] at count
    simp only [List.map_cons,List.pairwise_cons] at up
    have here := above y (by simp)
    have beyond : ∀ z ∈ ys, y.val + 1 ≤ z.val := fun z h => up.1 _ (List.mem_map.mpr ⟨z,h,rfl⟩)
    have wide : ∀ j, i ≤ j → (joined (p.groups.val.take i)).Sublist (joined (p.groups.val.take j)) := by
      intro j le
      unfold joined
      exact ((List.take_sublist_take_left le).map _).flatten
    rw [signature.select.union_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · simp only [fetch,deref_val,bind_ok]
      cases read : p.groups.val[y.val]? with
      | none => exact ih it' v (y.val+1) rest' (by omega) up.2 beyond (sub.trans (wide _ (by omega)))
      | some w =>
        dsimp only
        have grown : joined (p.groups.val.take (y.val+1)) = joined (p.groups.val.take y.val) ++ w.val := by
          unfold joined
          rw [List.take_add_one,read]
          simp
        have all : (joined (p.groups.val.take (y.val+1))).length ≤ (joined p.groups.val).length := by
          unfold joined
          exact ((List.take_sublist (y.val+1) _).map _).flatten.length_le
        have few := (sub.trans (wide y.val here)).length_le
        rw [grown,List.length_append] at all
        step with append_runs v (alloc.vec.Vec.deref w) (by simp only [deref_val]; omega) as ⟨x,eq⟩
        refine ih it' x (y.val+1) rest' (by omega) up.2 beyond ?_
        rw [eq,grown]
        exact (sub.trans (wide y.val here)).append (by simp)
    · exact ih it' v (y.val+1) rest' (by omega) up.2 beyond (sub.trans (wide _ (by omega)))

theorem union_runs (parted : Parted xs p) (few : xs.length ≤ Usize.max) {parts : Slice Usize}
    (up : (parts.val.map UScalar.val).Pairwise (· < ·)) (until' : Usize) :
    signature.select.union p parts until' ⦃ w => w.val.Sublist (joined p.groups.val) ⦄ := by
  have total : (joined p.groups.val).length ≤ Usize.max := by
    have := parted.total
    unfold joined
    rw [List.length_flatten,List.map_map]
    exact this.trans few
  unfold signature.select.union
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  exact union_loop_runs until' total parts.val ⟨⟨parts,0⟩,0#usize⟩ _ 0 (by simpa using rest_start parts)
    (by simp) up (by simp) (by simp)

theorem joined_once (parted : Parted xs p) (once : xs.Nodup) : (joined p.groups.val).Nodup := parted.once once

theorem joined_low (parted : Parted xs p) {a : Nat} (low : ∀ k ∈ xs, k.val < a) :
    ∀ k ∈ joined p.groups.val, k.val < a := by
  intro k mem
  unfold joined at mem
  rw [List.mem_flatten] at mem
  obtain ⟨l,inside,here⟩ := mem
  obtain ⟨w,at',rfl⟩ := List.mem_map.mp inside
  exact low k (parted.member at' k here)

/-- One answer is final in both tables. -/
theorem choose_runs (cells : Cells g c.system r) (k : Key) {o : Option signature.Answer}
    (ok : ∀ a, o = some a → Shelved g a) :
    signature.select.Selection.choose c r k o ⦃ d q => Cells g c.system q ∧
      d = {c with answers := d.answers} ∧ d.answers.val.length = c.answers.val.length ∧
      (Stocked g c.answers.val → Stocked g d.answers.val) ⦄ := by
  unfold signature.select.Selection.choose
  step with reading_final_runs cells k ok as ⟨q,cells'⟩
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
  cases slot : c.answers.val[k.val]? with
  | none =>
    simp only [RustM3.Slots.untouched]
    exact returns rfl ⟨cells',rfl,rfl,fun ok => ok⟩
  | some a =>
    refine returns rfl ⟨cells',rfl,edited_size _ _ _,fun old b mem => ?_⟩
    have := written_all (v := c.answers) (i := k) (x := o) (P := fun z => ∀ a, z = some a → Shelved g a)
      (fun z mem a eq => old a (eq ▸ mem)) ok
    exact this _ mem b rfl

private theorem publish_loop_runs {vs : Slice (Option signature.Answer)} (ok : Stocked g vs.val) :
    ∀ (ks : List Key) (it : Cursor Key) (c : signature.Selection) (r : signature.rounds.Reading),
      Rest it.iter ks → it.count.val + ks.length ≤ Usize.max → Cells g c.system r →
      signature.select.Selection.publish_loop it c r vs ⦃ d q => Cells g c.system q ∧
        d = {c with answers := d.answers} ∧ d.answers.val.length = c.answers.val.length ∧
        (Stocked g c.answers.val → Stocked g d.answers.val) ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it c r rest count cells
    rw [signature.select.Selection.publish_loop.eq_def,last rest,bind_ok]
    exact returns rfl ⟨cells,rfl,rfl,fun ok => ok⟩
  | cons k ks ih =>
    intro it c r rest count cells
    obtain ⟨it',next,rest',step⟩ := advance rest count
    simp only [List.length_cons] at count
    rw [signature.select.Selection.publish_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,fetch,bind_ok]
    cases read : vs.val[it.count.val]? with
    | none => exact ih it' c r rest' (by omega) cells
    | some o =>
      dsimp only
      step with choose_runs cells k (o := o) (fun a eq => ok a (eq ▸ List.mem_of_getElem? read))
        as ⟨d,q,cells',frame,size,stored⟩
      have same : d.system = c.system := by rw [frame]
      refine WP.spec_mono (ih it' d q rest' (by omega) (same ▸ cells')) ?_
      rintro ⟨e,z⟩ ⟨cells2,frame2,size2,stored2⟩
      refine ⟨same ▸ cells2,?_,size2.trans size,fun ok => stored2 (stored ok)⟩
      rw [frame2,frame]

theorem publish_runs (cells : Cells g c.system r) (ks : Slice Key) {vs : Slice (Option signature.Answer)}
    (ok : Stocked g vs.val) :
    signature.select.Selection.publish c r ks vs ⦃ d q => Cells g c.system q ∧
      d = {c with answers := d.answers} ∧ d.answers.val.length = c.answers.val.length ∧
      (Stocked g c.answers.val → Stocked g d.answers.val) ⦄ := by
  unfold signature.select.Selection.publish
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  exact publish_loop_runs ok ks.val ⟨⟨ks,0⟩,0#usize⟩ c r (by simpa using rest_start ks) (by simp) cells

private theorem record_loop_runs : ∀ (ks : List Key) (it : Iter Key) (c : signature.Selection)
    (r : signature.rounds.Reading), Rest it ks → (∀ k ∈ ks, k.val < c.system.equations.val.length) →
      Cells g c.system r →
      signature.select.Selection.record_local_loop it c r ⦃ d q => Cells g c.system q ∧
        d = {c with answers := d.answers} ∧ d.answers.val.length = c.answers.val.length ∧
        (Stocked g c.answers.val → Stocked g d.answers.val) ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it c r rest low cells
    rw [signature.select.Selection.record_local_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨cells,rfl,rfl,fun ok => ok⟩
  | cons k ks ih =>
    intro it c r rest low cells
    obtain ⟨it',next,rest'⟩ := more rest
    rw [signature.select.Selection.record_local_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with reading_get_runs cells (low k (by simp)) as ⟨o,ok⟩
    step with choose_runs cells k ok as ⟨d,q,cells',frame,size,stored⟩
    have same : d.system = c.system := by rw [frame]
    refine WP.spec_mono (ih it' d q rest' (fun k h => by rw [same]; exact low k (by simp [h]))
      (same ▸ cells')) ?_
    rintro ⟨e,z⟩ ⟨cells2,frame2,size2,stored2⟩
    refine ⟨same ▸ cells2,?_,size2.trans size,fun ok => stored2 (stored ok)⟩
    rw [frame2,frame]

/-- New answers alone are a turn without refusals. -/
theorem turned_answers (ok : Live g s f t R c.system M N P m r) (cells : Cells g c.system q)
    (frame : d = {c with answers := d.answers}) (size : d.answers.val.length = c.answers.val.length)
    (stored : Stocked g c.answers.val → Stocked g d.answers.val) : Turned M N P g c m 0 d g q m := by
  have same : d.refusals = c.refusals := by rw [frame]
  refine ⟨ok.stays (.refl m) cells,?_,size,stored,by rw [same]; simp,by rw [same]; exact fun ok => ok⟩
  rw [same]
  exact frame

private theorem local_loop_runs (ks : Slice Key) (low : ∀ k ∈ ks.val, k.val < c.system.equations.val.length)
    (ok : Live g s f t R c.system M N P m r) : ∀ (xs : List Key) (it : Iter Key), Rest it xs →
      (∀ k ∈ xs, k.val < c.system.equations.val.length) →
      signature.select.Selection.local_loop it c.finished c.system c.plans c.forms c.bundles c.gates c.cycles
        c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted r ks
        ⦃ _l d q => Turned M N P g c m 0 d g q m ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it rest inside
    rw [signature.select.Selection.local_loop.eq_def,exhausted rest,bind_ok]
    simp only [uncurry_apply_pair]
    refine via (fun p => Turned M N P g c m 0 p.1 g p.2 m) ?_ ?_
    · unfold signature.select.Selection.record_local
      simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
      refine WP.spec_mono (record_loop_runs ks.val ⟨ks,0⟩ c r (rest_start ks) low ok.cells) ?_
      rintro ⟨d,q⟩ ⟨cells,frame,size,stored⟩
      exact turned_answers ok cells frame size stored
    · rintro ⟨d,q⟩ done
      exact returns rfl done
  | cons k xs ih =>
    intro it rest inside
    obtain ⟨it',next,rest'⟩ := more rest
    rw [signature.select.Selection.local_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with reading_get_runs ok.cells (inside k (by simp)) as ⟨o,_⟩
    cases o <;> simp only [Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_true,ite_false]
    · exact returns rfl (.searched (ok.stays (.refl m) ok.cells))
    · exact ih it' rest' fun k h => inside k (by simp [h])

theorem stop_later (m : budget.Meter) (x : budget.Stop) :
    budget.Meter.stop m x ⦃ u => Later m u ∧ u.failure ≠ none ⦄ := by
  unfold budget.Meter.stop
  dsimp only
  split
  · rename_i clean
    exact returns rfl ⟨⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl,le_rfl,le_rfl,by simp⟩,by simp⟩
  · rename_i bad
    exact returns rfl ⟨.refl m,by intro eq; simp [eq] at bad⟩

/-- A component with known keys, each once. -/
structure Keys (y : signature.System) (ks : List Key) : Prop where
  once : ks.Nodup
  low : ∀ k ∈ ks, k.val < y.equations.val.length

theorem Keys.few (a : Keys y ks) : ks.length ≤ y.equations.val.length := by
  have once : (ks.map UScalar.val).Nodup := a.once.map fun a b eq => UScalar.eq_of_val_eq eq
  have := (List.subperm_of_subset once (l₂ := List.range y.equations.val.length) (by
    intro i mem
    obtain ⟨k,here,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (a.low k here))).length_le
  simpa using this

theorem Keys.sub (a : Keys y ks) (b : xs.Sublist ks) : Keys y xs :=
  ⟨a.once.sublist b,fun k mem => a.low k (b.subset mem)⟩

theorem Keys.domain (a : Keys y ks) (room : Space g y M N P) {xs : Slice Key} (eq : xs.val = ks) :
    signature.components.Domain.of y xs ⦃ d => Domained y d ∧ d.keys.val = ks ∧ d.links.val.Sublist ks ⦄ := by
  have := room.reads
  subst eq
  exact domain_runs xs a.once a.low (by omega)

/-- The choice of one component. -/
theorem local_runs (ok : Live g s f t R c.system M N P m r) (keys : Slice Key) (good : Keys c.system keys.val) :
    signature.select.Selection.local c g s r keys m ⦃ _l d h q u => Turned M N P g c m 0 d h q u ⦄ := by
  unfold signature.select.Selection.local
  step with good.domain ok.room rfl as ⟨d,dom,same,links⟩
  split
  · step with stop_later as ⟨u,later,_⟩
    exact .searched (ok.stays later ok.cells)
  split
  · refine via (fun p => Solved M N P c.system g m p.1 p.2.1 p.2.2) ?_ ?_
    · split
      · rename_i one
        obtain ⟨k,here⟩ : ∃ k, k ∈ keys.val := List.exists_mem_of_length_pos (by
          have := congrArg UScalar.val one
          simp at this
          omega)
        step with internal_read_runs ok.fits good.low as ⟨b⟩
        step with component_runs composing comparing ok good.low (first_list ok.fits (good.low k here)) b
          as ⟨q,h,u,solved⟩
        exact solved
      · step with classify_runs composing comparing ok dom as ⟨q,h,u,solved⟩
        exact solved
    rintro ⟨h,q,u⟩ solved
    simp only [uncurry_apply_pair,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
      at solved ⊢
    have next := ok.next solved
    step with local_loop_runs keys good.low next keys.val ⟨keys,0⟩ (rest_start keys) good.low as ⟨l,d,z,turned⟩
    exact (Turned.searched solved).trans turned
  · step with search_runs ok dom (same ▸ links) as ⟨v,h,q,u,solved,stored⟩
    have next := ok.next solved
    cases v.failure with
    | none =>
      dsimp only
      step with publish_runs next.cells keys (vs := alloc.vec.Vec.deref v.chosen) (by simpa using stored)
        as ⟨d,z,cells,frame,size,kept⟩
      exact (Turned.searched solved).trans (turned_answers next cells frame size kept)
    | some e =>
      dsimp only
      have blank : alloc.vec.Vec.is_empty v.chosen ⦃ _b => True ⦄ := returns rfl trivial
      step with blank as ⟨b⟩
      exact .searched solved

end RustM4.Configured.SourceSelecting
