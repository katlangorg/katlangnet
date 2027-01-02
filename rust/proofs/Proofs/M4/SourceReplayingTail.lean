import Proofs.M4.SourceReplayingFlat
import Proofs.M4.SourceReplayingBounds

/-! What the callees of a body supply together, and the part of it that the
body does not bind itself. Each merge is kept under its key. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h : graph.Graph} {M N H n : Nat} {ns : List Nat} {S : catalog.Key → Prop} {l : graph.Patterns} {s : scope.Scopes}
  {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop} {x : signature.lists.Lists}

/-- A shelf with the words of its lists. -/
structure Worded (g : graph.Graph) (M N : Nat) (ns : List Nat) : Prop where
  shelf : Shelf g M N
  count : ns.length ≤ N
  words : ∀ x ∈ ns, x < g.names.words.val.length
  names : ∀ v ∈ g.patterns.val, Listed ns v.val

/-- A loop that copies a slice behind a vector. -/
def Copies (loop : core.slice.iter.Iter graph.Pattern → alloc.vec.Vec graph.Pattern →
    Result (alloc.vec.Vec graph.Pattern)) : Prop :=
  ∀ it out, loop it out = (do
    let (o,it') ← core.slice.iter.IteratorSliceIter.next it
    match o with
    | none => ok out
    | some p => do
      let out' ← alloc.vec.Vec.push out p
      loop it' out')

theorem pushing {loop : core.slice.iter.Iter graph.Pattern → alloc.vec.Vec graph.Pattern →
    Result (alloc.vec.Vec graph.Pattern)} (unroll : Copies loop) :
    ∀ (xs : List graph.Pattern) (it : core.slice.iter.Iter graph.Pattern) (out : alloc.vec.Vec graph.Pattern), Rest it xs →
      out.val.length + xs.length ≤ Usize.max → loop it out ⦃ z => z.val = out.val ++ xs ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _
    rw [unroll,exhausted rest,bind_ok]
    exact returns rfl (by simp)
  | cons x xs ih =>
    intro it out rest size
    simp only [List.length_cons] at size
    obtain ⟨j,next,after⟩ := more rest
    obtain ⟨z,run,eq⟩ := RustM2.push out x (by omega)
    rw [unroll,next,bind_ok]
    simp only [uncurry_apply_pair]
    rw [run,bind_ok]
    refine WP.spec_mono (ih j z after (by rw [eq]; simp; omega)) fun r same => ?_
    rw [same,eq]; simp

/-- A loop that gathers the lists of some callees, also as a key. -/
private theorem gathering {loop : core.slice.iter.Iter signature.lists.Lift → catalog.Key →
      alloc.vec.Vec graph.Patterns → Result (catalog.Key × alloc.vec.Vec graph.Patterns)}
    (unroll : ∀ it key out, loop it key out = (do
      let (o,it') ← core.slice.iter.IteratorSliceIter.next it
      match o with
      | none => ok (key,out)
      | some z => do
        let v ← alloc.vec.Vec.push key.symbols z.list
        let out' ← alloc.vec.Vec.push out z.list
        loop it' {key with symbols := v} out')) :
    ∀ (xs : List signature.lists.Lift) (it : core.slice.iter.Iter signature.lists.Lift) (key : catalog.Key)
      (out : alloc.vec.Vec graph.Patterns), Rest it xs → key.symbols.val.length + xs.length ≤ Usize.max →
      out.val.length + xs.length ≤ Usize.max →
      loop it key out ⦃ _k z => z.val = out.val ++ xs.map (·.list) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it key out rest _ _
    rw [unroll,exhausted rest,bind_ok]
    exact returns rfl (by simp)
  | cons x xs ih =>
    intro it key out rest wide size
    simp only [List.length_cons] at size wide
    obtain ⟨j,next,after⟩ := more rest
    obtain ⟨v,run,eq⟩ := RustM2.push key.symbols x.list (by omega)
    obtain ⟨z,put,same⟩ := RustM2.push out x.list (by omega)
    rw [unroll,next,bind_ok]
    simp only [uncurry_apply_pair]
    rw [run,bind_ok,put,bind_ok]
    refine WP.spec_mono (ih j _ z after (by rw [eq]; simp; omega) (by rw [same]; simp; omega)) ?_
    rintro ⟨k,r⟩ done
    simp only [WP.uncurry'_pair] at done ⊢
    rw [done,same]; simp

/-- The common part of every branch of `tail`. -/
private def collected (loop : core.slice.iter.Iter signature.lists.Lift → catalog.Key →
      alloc.vec.Vec graph.Patterns → Result (catalog.Key × alloc.vec.Vec graph.Patterns))
    (self : signature.lists.Lists) (arena : graph.Graph) (scopes : scope.Scopes) (lifts : Slice signature.lists.Lift) :
    Result ((Option (graph.Patterns × signature.lists.Form)) × signature.lists.Lists × graph.Graph) := do
  let key ← catalog.Key.new
  let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter lifts
  let (key1, lists) ← loop iter key (alloc.vec.Vec.new graph.Patterns)
  let o1 ← catalog.Table.get self.merged key1
  let (i1, t, t1, t2, t3, t4, arena1, found) ←
    match o1 with
    | none =>
      do
      let s := alloc.vec.Vec.deref lists
      let i2 ← scope.Index.new Unit
      let (list, arena2) ← signature.shapes.merged arena scopes s i2
      let (tail, self1) ← katlang_kernel.signature.lists.Lists.remaining self arena2 list
      let t5 ← catalog.Table.insert self1.merged key1 tail
      ok (self1.forms, self1.contents, t5, self1.parts, self1.views, self1.facts, arena2, tail)
    | some known =>
      ok (self.forms, self.contents, self.merged, self.parts, self.views, self.facts, arena, known)
  match found with
  | none =>
    ok (none, { forms := i1, contents := t, merged := t1, parts := t2, views := t3, facts := t4 }, arena1)
  | some shared =>
    ok (some (shared, { head := 0#usize, shared }),
      { forms := i1, contents := t, merged := t1, parts := t2, views := t3, facts := t4 }, arena1)

/-- What one merge leaves. -/
structure Merging (g : graph.Graph) (M N H : Nat) (ns : List Nat) (S : catalog.Key → Prop) (n : Nat) (y : signature.lists.Lists)
    (h : graph.Graph) : Prop where
  adds : Adds g h
  home : Worded h M N ns
  tables : Listing h N H S y n
  lists : h.patterns.val.length ≤ 2 * g.patterns.val.length + 1

private theorem collected_runs (world : World g s f t R) (home : Worded g M N ns) (e : Listing g N H S x n)
    (walk : N + g.patterns.val.length ≤ M) (wide : 4 * M + 4 ≤ Usize.max) (room : n + 1 < Usize.max)
    (lifts : Slice signature.lists.Lift) (low : ∀ z ∈ lifts.val, z.list.val < g.patterns.val.length)
    {loop} (gathers : ∀ (xs : List signature.lists.Lift) (it : core.slice.iter.Iter signature.lists.Lift)
      (key : catalog.Key) (out : alloc.vec.Vec graph.Patterns), Rest it xs →
      key.symbols.val.length + xs.length ≤ Usize.max → out.val.length + xs.length ≤ Usize.max →
      loop it key out ⦃ _k z => z.val = out.val ++ xs.map (·.list) ⦄) :
    collected loop x g s lifts ⦃ o y h => Merging g M N H ns S (n+2) y h ∧ ∀ q, o = some q → Headed h N H q.1 q.2 ⦄ := by
  have count := home.count
  unfold collected
  refine via (fun k : catalog.Key => k.symbols.val = []) ?_ ?_
  · unfold catalog.Key.new; exact returns rfl rfl
  intro key blank
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine WP.spec_bind (gathers lifts.val _ key _ (rest_start lifts) (by rw [blank]; simp) (by simp)) ?_
  rintro ⟨key1,lists⟩ all
  simp only [uncurry_apply_pair,WP.uncurry'_pair] at all ⊢
  step with e.merged.found key1 as ⟨o,known,_⟩
  refine via (fun z => Merging g M N H ns S (n+2) ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1⟩ z.2.2.2.2.2.2.1 ∧
    ∀ p, z.2.2.2.2.2.2.2 = some p → Joint z.2.2.2.2.2.2.1 N H p) ?_ ?_
  · cases o with
    | some r =>
      exact returns rfl ⟨⟨.refl g,home,e.mono le_rfl (by omega),by
        show g.patterns.val.length ≤ _; omega⟩,fun p eq => known r rfl p eq⟩
    | none =>
      dsimp only
      step with Pool.fresh (· ∈ ns) ns (fun _ h => h) as ⟨seen,pool⟩
      have d : (alloc.vec.Vec.deref lists).val = lists.val := Slice.from_val _ _
      refine WP.spec_bind (merged_runs world home.shelf home.names count home.words walk (by omega) (by omega)
        (alloc.vec.Vec.deref lists) (by
          rw [d,all]
          intro z mem
          have mem : z ∈ lifts.val.map (·.list) := mem
          obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
          exact low y hit) pool) ?_
      rintro ⟨l,h⟩ ⟨adds,shelf,names,here,more,short⟩
      simp only [uncurry_apply_pair]
      have grown := adds.count
      have joint : Joint h N H l := ⟨here,fun v xs read e => by have := short v xs read e; omega⟩
      step with remaining_runs (e.adds home.shelf adds) shelf (by omega) joint (by omega) as ⟨o,y,after,good⟩
      step with after.merged.noted key1 (x := o) good room as ⟨m,filled,_,_⟩
      have later := after.mono (m := n + 2) le_rfl (by omega)
      have same : h.names = g.names := by rw [adds.program]
      exact ⟨⟨adds,⟨shelf,count,by rw [same]; exact home.words,names⟩,
        ⟨later.forms,later.contents,filled,later.parts,later.views,later.facts⟩,more⟩,good⟩
  rintro ⟨i1,t,t1,t2,t3,t4,h,found⟩ ⟨state,good⟩
  simp only [uncurry_apply_pair] at state good ⊢
  cases found with
  | none => exact returns rfl ⟨state,fun _ no => by cases no⟩
  | some p => exact returns rfl ⟨state,fun _ eq => by cases eq; exact (good p rfl).whole rfl⟩

/-- What the callees supply together has a form. -/
theorem tail_runs (world : World g s f t R) (home : Worded g M N ns) (e : Listing g N H S x n)
    (walk : N + g.patterns.val.length ≤ M) (wide : 4 * M + 4 ≤ Usize.max) (room : n + 1 < Usize.max)
    (lifts : Slice signature.lists.Lift) (low : ∀ z ∈ lifts.val, z.list.val < g.patterns.val.length) :
    katlang_kernel.signature.lists.Lists.tail x g s lifts ⦃ o y h => Merging g M N H ns S (n+2) y h ∧
      ∀ q, o = some q → Headed h N H q.1 q.2 ⦄ := by
  unfold katlang_kernel.signature.lists.Lists.tail
  dsimp only
  split
  · step with fetched as ⟨o,at'⟩
    cases o with
    | none => exact collected_runs world home e walk wide room lifts low (gathering fun _ _ _ =>
        signature.lists.Lists.tail_loop0.eq_def ..)
    | some z =>
      dsimp only
      step with e.forms.found z.list as ⟨o1,known⟩
      cases o1 with
      | none => exact collected_runs world home e walk wide room lifts low (gathering fun _ _ _ =>
          signature.lists.Lists.tail_loop1.eq_def ..)
      | some form =>
        exact returns rfl ⟨⟨.refl g,home,e.mono le_rfl (by omega),by omega⟩,fun q eq => by
          cases eq; exact known form rfl⟩
  · exact collected_runs world home e walk wide room lifts low (gathering fun _ _ _ =>
      signature.lists.Lists.tail_loop2.eq_def ..)

private theorem part_loop : ∀ (xs : List graph.Name) (it : core.slice.iter.Iter graph.Name)
    (out : alloc.vec.Vec Usize), Rest it xs → out.val.length + xs.length ≤ Usize.max →
      signature.lists.Lists.part_loop it out ⦃ _z => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _
    rw [signature.lists.Lists.part_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons x xs ih =>
    intro it out rest size
    simp only [List.length_cons] at size
    obtain ⟨j,next,after⟩ := more rest
    rw [signature.lists.Lists.part_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨z,run,eq⟩ := RustM2.push out x (by omega)
    rw [run,bind_ok]
    exact ih j z after (by rw [eq]; simp; omega)

/-- The part of a shared list without some of its names. -/
theorem part_runs (world : World g s f t R) (home : Worded g M N ns) (e : Listing g N H S x n)
    (walk : N + g.patterns.val.length ≤ M) (wide : 4 * M + 4 ≤ Usize.max) (room : n + 1 < Usize.max)
    (j : Joint g N H l) (names : Slice graph.Name) (few : names.val.length ≤ ns.length)
    (all : ∀ x ∈ names.val, x.val ∈ ns) :
    katlang_kernel.signature.lists.Lists.part x g s l names ⦃ o y h => Merging g M N H ns S (n+2) y h ∧
      ∀ p, o = some p → Joint h N H p ⦄ := by
  have count := home.count
  unfold katlang_kernel.signature.lists.Lists.part
  step with emptiness as ⟨b⟩
  split
  · exact returns rfl ⟨⟨.refl g,home,e.mono le_rfl (by omega),by omega⟩,fun p eq => by cases eq; exact j⟩
  refine via (fun k : catalog.Key => k.symbols.val = []) ?_ ?_
  · unfold catalog.Key.new; exact returns rfl rfl
  intro key blank
  obtain ⟨v,run,eq⟩ := RustM2.push key.symbols l (by rw [blank]; simp only [List.length_nil]; omega)
  rw [run,bind_ok]
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine WP.spec_bind (part_loop names.val _ v (rest_start names)
    (by rw [eq,blank]; simp only [List.nil_append,List.length_singleton]; omega)) ?_
  intro v1 _
  step with e.parts.found {key with symbols := v1} as ⟨o,known,_⟩
  cases o with
  | some r => exact returns rfl ⟨⟨.refl g,home,e.mono le_rfl (by omega),by omega⟩,fun p eq => known r rfl p eq⟩
  | none =>
    simp only [lift,bind_ok]
    step with excluding_runs (by omega) names all as ⟨seen,ws,pool⟩
    refine WP.spec_bind (merged_runs world home.shelf home.names count home.words walk (by omega) (by omega)
      _ (by
        intro z mem
        have : z = l := by simpa using mem
        exact this ▸ j.here) pool) ?_
    rintro ⟨r,h⟩ ⟨adds,shelf,names',here,more,short⟩
    simp only [uncurry_apply_pair]
    have grown := adds.count
    have joint : Joint h N H r := ⟨here,fun v xs read e => by have := short v xs read e; omega⟩
    step with remaining_runs (e.adds home.shelf adds) shelf (by omega) joint (by omega) as ⟨o,y,after,good⟩
    step with after.parts.noted {key with symbols := v1} (x := o) good room as ⟨m,filled,_,_⟩
    have later := after.mono (m := n + 2) le_rfl (by omega)
    have same : h.names = g.names := by rw [adds.program]
    exact ⟨⟨adds,⟨shelf,count,by rw [same]; exact home.words,names'⟩,
      ⟨later.forms,later.contents,later.merged,filled,later.views,later.facts⟩,more⟩,good⟩

end RustM4.Configured.SourceReplaying
