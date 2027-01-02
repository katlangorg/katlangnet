import Proofs.M4.SourceReplayingTail
import Proofs.M4.SourceReplayingSifted

/-! The list of one body: its own entries, what it still takes of a head, and
one shared list. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h a b : graph.Graph} {M N H L n : Nat} {ns : List Nat} {S : catalog.Key → Prop} {ps qs xs ys : List graph.Pattern} {l : graph.Patterns} {s : scope.Scopes}
  {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop} {x y : signature.lists.Lists}
  {v w : alloc.vec.Vec graph.Pattern} {eq : signature.Equation}

/-- A list without groups before another list. -/
theorem Bare.before (e : Patterns.Expansion g qs ys) : ∀ {ps : List graph.Pattern}, Bare ps →
    Patterns.Expansion g (ps ++ qs) (ps ++ ys)
  | [], _ => e
  | p::ps, bare => by
    have here := bare p List.mem_cons_self
    have := Patterns.Expansion.node (g := g) (p := p) (ps := ps ++ qs) (children := []) (below := []) (rest := ps ++ ys)
      (by rw [here]; rfl) .empty (Bare.before e fun x mem => bare x (List.mem_cons_of_mem _ mem))
    simpa using this

theorem Bare.own (bare : Bare ps) : Patterns.Expansion g ps ps := by
  simpa using Bare.before (g := g) (qs := []) (ys := []) .empty bare

theorem Bare.append (one : Bare ps) (two : Bare qs) : Bare (ps ++ qs) := fun p mem =>
  (List.mem_append.mp mem).elim (one p) (two p)

theorem Bare.twins (bare : Bare ps) (same : List.Forall₂ Twin ps qs) : Bare qs := by
  induction same with
  | nil => exact fun _ no => absurd no List.not_mem_nil
  | cons one _ ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact one.1 ▸ bare _ List.mem_cons_self
    · exact ih (fun x hit => bare x (List.mem_cons_of_mem _ hit)) p rest

/-- A copy of a list has a walk of the same length. -/
theorem copied_walk (e : Patterns.Expansion g ps xs) : ∀ {qs}, List.Forall₂ Twin ps qs →
    ∃ ys, Patterns.Expansion g qs ys ∧ ys.length = xs.length := by
  induction e with
  | empty => intro qs same; cases same; exact ⟨[],.empty,rfl⟩
  | node here below _ _ ih =>
    intro qs same
    cases same with
    | cons one rest =>
      obtain ⟨ys,walk,size⟩ := ih rest
      exact ⟨_,.node (by rw [← one.1]; exact here) below walk,by simp [size]⟩

/-- One more list with a bounded walk. -/
theorem Worded.more (home : Worded g M N ns) (program : h = {g with patterns := h.patterns})
    (stored : h.patterns.val = g.patterns.val ++ [w]) (walk : Patterns.Expansion h w.val xs) (small : xs.length ≤ M)
    (names : Listed ns w.val) : Adds g h ∧ Worded h M N ns := by
  have adds : Adds g h := ⟨program,by rw [stored]; exact List.prefix_append ..⟩
  have same : h.names = g.names := by rw [program]
  have all : ∀ v ∈ h.patterns.val, Listed ns v.val := by
    intro v mem
    rw [stored,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact home.names v old
    · exact names
  have words : ∀ x ∈ ns, x < h.names.words.val.length := by rw [same]; exact home.words
  refine ⟨adds,⟨⟨fun v mem => ?_,ns,home.count,words,all⟩,home.count,words,all⟩⟩
  rw [stored,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · obtain ⟨ys,e,few⟩ := home.shelf.finite v old
    exact ⟨ys,adds.expansion e,few⟩
  · exact ⟨xs,walk,small⟩

/-- What a composition leaves: at most `c` lists, and tables with at most `k` entries. The
new list is bounded by its own length `K`. -/
structure Composed (g : graph.Graph) (M N H : Nat) (ns : List Nat) (S : catalog.Key → Prop) (c k : Nat) (l : graph.Patterns)
    (y : signature.lists.Lists) (h : graph.Graph) : Prop where
  adds : Adds g h
  home : Worded h M N ns
  lists : h.patterns.val.length ≤ c
  here : l.val < h.patterns.val.length
  bounded : ∀ v K, h.patterns.val[l.val]? = some v → H ≤ K → v.val.length ≤ K →
    Joint h N K l ∧ Listing h N K S y k

/-- The rest of a composition, once the bound names are known. The code has it three times. -/
def joined (loop1 loop2 : core.slice.iter.Iter graph.Pattern → alloc.vec.Vec graph.Pattern →
      Result (alloc.vec.Vec graph.Pattern)) (eq : signature.Equation) (x : signature.lists.Lists)
    (arena1 : graph.Graph) (scopes : scope.Scopes) (form : signature.lists.Form)
    (ahead within : alloc.vec.Vec graph.Name) (items «local» : alloc.vec.Vec graph.Pattern) (b1 : Bool) :
    Result (graph.Patterns × signature.lists.Lists × graph.Graph) := do
  let (arena2, local1) ←
    if b1
    then ok (arena1, «local»)
    else
      do
      let (list, arena3) ← graph.Graph.signature arena1 «local»
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ list ]))
      let s2 := alloc.vec.Vec.deref ahead
      let i ← signature.lists.excluding s2
      let (kept, arena4) ← signature.shapes.merged arena3 scopes s1 i
      let local2 ← signature.shapes.copy_own arena4 kept
      ok (arena4, local2)
  let s1 := alloc.vec.Vec.deref local1
  let iter ← core.slice.Slice.iter s1
  let items1 ← loop1 iter items
  let head := alloc.vec.Vec.len items1
  let s2 := alloc.vec.Vec.deref within
  let (o1, self2, arena3) ← katlang_kernel.signature.lists.Lists.part x arena2 scopes form.shared s2
  match o1 with
  | none =>
    let b3 ← alloc.vec.Vec.is_empty local1
    if b3
    then ok (eq.own, self2, arena3)
    else
      let (list, arena4) ← graph.Graph.signature arena3 items1
      let (tail1, self3) ← katlang_kernel.signature.lists.Lists.flat self2 arena4 list
      ok (tail1, self3, arena4)
  | some shared =>
    if head = 0#usize
    then ok (shared, self2, arena3)
    else
      let s3 ← graph.Graph.items arena3 shared
      let iter1 ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s3
      let items2 ← loop2 iter1 items1
      let (list, arena4) ← graph.Graph.signature arena3 items2
      let (_, i) ← scope.Index.insert self2.forms list 0#usize ({ head, shared } : signature.lists.Form)
      ok (list, { self2 with forms := i }, arena4)

/-- The head that stays of another list. It has at most one new list for the
names that go and one for those that stay. -/
private theorem kept_runs (world : World g s f t R) (home : Worded g M N ns) (few : ns.length < Usize.max)
    (room : g.patterns.val.length + 1 < Usize.max) (ahead : alloc.vec.Vec graph.Name) (all : ∀ x ∈ ahead.val, x.val ∈ ns)
    {u : alloc.vec.Vec graph.Pattern} (bare : Bare u.val) (names : Listed ns u.val)
    (small : u.val.length ≤ M) (b1 : Bool) :
    (if b1 then ok (g, u) else do
      let (list, arena3) ← graph.Graph.signature g u
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ list ]))
      let s2 := alloc.vec.Vec.deref ahead
      let i ← signature.lists.excluding s2
      let (kept, arena4) ← signature.shapes.merged arena3 s s1 i
      let local2 ← signature.shapes.copy_own arena4 kept
      ok (arena4, local2)) ⦃ h z => Adds g h ∧ Worded h M N ns ∧
        h.patterns.val.length ≤ g.patterns.val.length + 2 ∧ Bare z.val ∧ Listed ns z.val ∧
          z.val.length ≤ u.val.length ⦄ := by
  cases b1
  case true =>
    simp only [ite_true]
    exact returns rfl ⟨.refl g,home,by omega,bare,names,le_rfl⟩
  simp only [Bool.false_eq_true,ite_false]
  step with signature_runs g u (by omega) as ⟨list,a,laid⟩
  obtain ⟨w,stored,twins⟩ := laid.added
  have plain := bare.twins twins
  obtain ⟨adds,home1⟩ := home.more laid.program stored plain.own (by rw [← twins.length_eq]; exact small)
    (names.twin twins)
  have count : a.patterns.val.length = g.patterns.val.length + 1 := by rw [stored]; simp
  have read : a.patterns.val[list.val]? = some w := by rw [stored,laid.place]; simp
  simp only [lift,bind_ok]
  step with excluding_runs few (alloc.vec.Vec.deref ahead) (by
    have d : (alloc.vec.Vec.deref ahead).val = ahead.val := Slice.from_val _ _
    rw [d]; exact all) as ⟨seen,ws,pool⟩
  refine WP.spec_bind (sifted_runs (world.adds adds) few read plain (names.twin twins) (by omega) (by simp) pool) ?_
  rintro ⟨kept,b⟩ ⟨program,place,v,stored',bare',less,names'⟩
  simp only [uncurry_apply_pair] at program place stored' ⊢
  obtain ⟨adds',home2⟩ := home1.more program stored' bare'.own (by have := twins.length_eq; omega) names'
  step with copy_runs (a := b) (c := kept) (v := v) (by rw [stored',place]; simp) as ⟨z,eq⟩
  refine ⟨adds.trans adds',home2,by rw [stored']; simp; omega,by rw [eq]; exact bare',by rw [eq]; exact names',?_⟩
  rw [eq,twins.length_eq]
  exact less

theorem walk_long (e : Patterns.Expansion g ps xs) : ps.length ≤ xs.length := by
  induction e with
  | empty => simp
  | node _ _ _ _ ih => simp only [List.length_cons,List.length_append]; omega

/-- Whether a vector is empty. -/
theorem blank_runs {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.is_empty v ⦃ b => b = true → v.val = [] ⦄ := by
  unfold alloc.vec.Vec.is_empty
  exact returns rfl fun eq => by simpa using eq

private theorem joined_runs (world : World g s f t R) (home : Worded g M N ns) (e : Listing g N H S x n)
    {loop1 loop2} (copy1 : Copies loop1) (copy2 : Copies loop2) {form : signature.lists.Form}
    (shared : Joint g N H form.shared) {o u items : alloc.vec.Vec graph.Pattern}
    (own : g.patterns.val[eq.own.val]? = some o) (bare : Bare o.val) (few : o.val.length ≤ L) (same : items.val = o.val)
    (plain : Bare u.val) (names : Listed ns u.val) (small : u.val.length ≤ H)
    (ahead within : alloc.vec.Vec graph.Name) (all1 : ∀ x ∈ ahead.val, x.val ∈ ns)
    (all2 : ∀ x ∈ within.val, x.val ∈ ns) (few2 : within.val.length ≤ ns.length)
    (big : L + 2 * H + N + (2 * g.patterns.val.length + 6) ≤ M) (wide : 4 * M + 4 ≤ Usize.max)
    (room : n + 3 < Usize.max) (b1 : Bool) :
    joined loop1 loop2 eq x g s form ahead within items u b1 ⦃ l y h =>
      Composed g M N H ns S (2 * g.patterns.val.length + 6) (n+3) l y h ⦄ := by
  have count := home.count
  unfold joined
  refine WP.spec_bind (kept_runs world home (by omega) (by omega) ahead all1 plain names (by omega) b1) ?_
  rintro ⟨a,z⟩ ⟨adds,home1,lists1,bare1,names1,small1⟩
  simp only [uncurry_apply_pair] at adds home1 lists1 bare1 names1 small1 ⊢
  simp only [core.slice.Slice.iter,bind_ok]
  have d : (alloc.vec.Vec.deref z).val = z.val := Slice.from_val _ _
  refine WP.spec_bind (pushing copy1 z.val _ items (by rw [← d]; exact rest_start _)
    (by rw [same]; omega)) ?_
  intro items1 eq1
  rw [same] at eq1
  have dw : (alloc.vec.Vec.deref within).val = within.val := Slice.from_val _ _
  refine WP.spec_bind (part_runs (world.adds adds) home1 (e.adds home.shelf adds) (by omega) wide (by omega)
    (shared.adds home.shelf adds) (alloc.vec.Vec.deref within) (by rw [dw]; exact few2) (by rw [dw]; exact all2)) ?_
  rintro ⟨o1,y,b⟩ ⟨⟨adds2,home2,tables,lists2⟩,good⟩
  simp only [uncurry_apply_pair] at adds2 home2 tables lists2 good ⊢
  have total := adds.trans adds2
  have front : Bare (o.val ++ z.val) := bare.append bare1
  have ownNames : Listed ns o.val := home.names o (List.mem_of_getElem? own)
  have here : eq.own.val < b.patterns.val.length := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp own).1 total.count
  cases o1 with
  | none =>
    dsimp only
    step with blank_runs as ⟨b3,_⟩
    split
    · refine returns rfl ⟨total,home2,by omega,here,fun v K read le size => ⟨⟨here,fun u xs read' walk => ?_⟩,
        tables.mono le (by omega)⟩⟩
      have old := total.kept own
      cases Option.some.inj (old.symm.trans read)
      cases Option.some.inj (old.symm.trans read')
      rw [bare.walk walk]
      omega
    step with signature_runs b items1 (by omega) as ⟨list,c,laid⟩
    obtain ⟨w,stored,twins⟩ := laid.added
    rw [eq1] at twins
    have clean := front.twins twins
    have long := twins.length_eq
    rw [List.length_append] at long
    obtain ⟨adds3,home3⟩ := home2.more laid.program stored clean.own (by omega)
      ((ownNames.append names1).twin twins)
    have read : c.patterns.val[list.val]? = some w := by rw [stored,laid.place]; simp
    have three : c.patterns.val.length = b.patterns.val.length + 1 := by rw [stored]; simp
    have joint : Joint c N (max H w.val.length) list := ⟨by rw [three,laid.place]; omega,fun u xs hit walk => by
      cases Option.some.inj (read.symm.trans hit)
      rw [clean.walk walk]
      omega⟩
    step with flat_runs ((tables.adds home2.shelf adds3).mono (by omega) le_rfl) home3.shelf (by omega) read joint
      (by omega) as ⟨q,y2,after,w2,at2,alike⟩
    refine ⟨total.trans adds3,home3,by omega,(List.getElem?_eq_some_iff.mp at2).1,fun v K hit le size => ?_⟩
    cases Option.some.inj (at2.symm.trans hit)
    have size' := alike.size
    exact ⟨(joint.alike home3.shelf read at2 alike).mono (by omega),after.mono (by omega) le_rfl⟩
  | some sh =>
    have joint2 := good sh rfl
    dsimp only
    split
    · exact returns rfl ⟨total,home2,by omega,joint2.here,fun v K _ le _ => ⟨joint2.mono le,tables.mono le (by omega)⟩⟩
    step with items_low joint2.here as ⟨s3,r,found,eq3⟩
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    obtain ⟨xs,walk,_⟩ := home2.shelf.finite r (List.mem_of_getElem? found)
    obtain ⟨bound1,bound2⟩ := joint2.walk r xs found walk
    have short := walk_long walk
    refine WP.spec_bind (pushing copy2 r.val _ items1 (by rw [← eq3]; exact rest_start s3)
      (by rw [eq1,List.length_append]; omega)) ?_
    intro items2 eq2
    step with signature_runs b items2 (by omega) as ⟨list,c,laid⟩
    obtain ⟨w,stored,twins⟩ := laid.added
    rw [eq2,eq1] at twins
    have program := laid.program
    have long := twins.length_eq
    simp only [List.length_append] at long
    obtain ⟨ys,walk',size⟩ := copied_walk (Bare.before walk front) twins
    simp only [List.length_append] at size
    have adds3 : Adds b c := ⟨laid.program,by rw [stored]; exact List.prefix_append ..⟩
    obtain ⟨_,home3⟩ := home2.more laid.program stored (adds3.expansion walk') (by omega)
      (((ownNames.append names1).append (home2.names r (List.mem_of_getElem? found))).twin twins)
    have read : c.patterns.val[list.val]? = some w := by rw [stored,laid.place]; simp
    have three : c.patterns.val.length = b.patterns.val.length + 1 := by rw [stored]; simp
    have joint : Joint c N (max H w.val.length) list := ⟨by rw [three,laid.place]; omega,fun u zs hit other => by
      cases Option.some.inj (read.symm.trans hit)
      rw [Patterns.Expansion.unique other (adds3.expansion walk')]
      omega⟩
    have later := (tables.adds home2.shelf adds3).mono (K := max H w.val.length) (by omega) le_rfl
    have head : (alloc.vec.Vec.len items1).val = o.val.length + z.val.length := by
      have : (alloc.vec.Vec.len items1).val = items1.val.length := by simp
      rw [this,eq1,List.length_append]
    step with later.forms.noted list (x := ⟨alloc.vec.Vec.len items1,sh⟩)
      ⟨joint,(joint2.adds home2.shelf adds3).mono (by omega),by show (alloc.vec.Vec.len items1).val ≤ _; omega,
        fun v hit => by
          cases Option.some.inj (read.symm.trans hit)
          show Bare (w.val.take (alloc.vec.Vec.len items1).val)
          have cut := List.forall₂_take (alloc.vec.Vec.len items1).val twins
          rw [head,← List.length_append,List.take_left] at cut
          rw [head,← List.length_append]
          exact front.twins cut⟩ (by omega) as ⟨fresh,i,forms⟩
    have last := later.mono (m := n + 2 + 1) le_rfl (by omega)
    have made : Listing c N (max H w.val.length) S {y with forms := i} (n + 2 + 1) :=
      ⟨forms,last.contents,last.merged,last.parts,last.views,last.facts⟩
    refine ⟨total.trans adds3,home3,by omega,joint.here,fun v K hit le size => ?_⟩
    cases Option.some.inj (read.symm.trans hit)
    exact ⟨joint.mono (by omega),made.mono (by omega) le_rfl⟩

private theorem copies0 : Copies signature.lists.Lists.compose_loop0 := fun it out =>
  signature.lists.Lists.compose_loop0.eq_def it out

private theorem copies1 : Copies signature.lists.Lists.compose_loop1 := fun it out =>
  signature.lists.Lists.compose_loop1.eq_def it out

private theorem copies2 : Copies signature.lists.Lists.compose_loop2 := fun it out =>
  signature.lists.Lists.compose_loop2.eq_def it out

private theorem copies3 : Copies signature.lists.Lists.compose_loop3 := fun it out =>
  signature.lists.Lists.compose_loop3.eq_def it out

private theorem copies4 : Copies signature.lists.Lists.compose_loop4 := fun it out =>
  signature.lists.Lists.compose_loop4.eq_def it out

private theorem copies5 : Copies signature.lists.Lists.compose_loop5 := fun it out =>
  signature.lists.Lists.compose_loop5.eq_def it out

/-- One composition returns. It adds at most `3 * lists + 8` lists. -/
theorem compose_runs (world : World g s f t R) (home : Worded g M N ns) (e : Listing g N H S x n)
    (owner : eq.owner.val < g.bodies.val.length) {o : alloc.vec.Vec graph.Pattern}
    (own : g.patterns.val[eq.own.val]? = some o) (bare : Bare o.val) (few : o.val.length ≤ L)
    (big : L + 2 * H + N + (4 * g.patterns.val.length + 8) ≤ M) (wide : 4 * M + 4 ≤ Usize.max)
    (room : n + 5 < Usize.max) (lifts : Slice signature.lists.Lift)
    (low : ∀ z ∈ lifts.val, z.list.val < g.patterns.val.length) :
    katlang_kernel.signature.lists.Lists.compose x g s eq lifts ⦃ l y h =>
      Composed g M N H ns S (4 * g.patterns.val.length + 8) (n+5) l y h ⦄ := by
  have count := home.count
  unfold katlang_kernel.signature.lists.Lists.compose
  refine WP.spec_bind (tail_runs world home e (by omega) wide (by omega) lifts low) ?_
  rintro ⟨q,y,a⟩ ⟨⟨adds,home1,tables,lists⟩,headed⟩
  simp only [uncurry_apply_pair] at adds home1 tables lists headed ⊢
  have own1 := adds.kept own
  have here : eq.own.val < a.patterns.val.length := (List.getElem?_eq_some_iff.mp own1).1
  have owner1 : eq.owner.val < a.bodies.val.length := by rw [adds.program]; exact owner
  cases q with
  | none =>
    exact returns rfl ⟨adds,home1,by omega,here,fun v K read le size => ⟨⟨here,fun u xs read' walk => by
      cases Option.some.inj (own1.symm.trans read)
      cases Option.some.inj (own1.symm.trans read')
      rw [bare.walk walk]
      omega⟩,tables.mono le (by omega)⟩⟩
  | some p =>
    obtain ⟨tail,form⟩ := p
    have head := headed _ rfl
    have world1 := world.adds adds
    have size : form.head.val ≤ H := head.head
    obtain ⟨v,read⟩ : ∃ v, a.patterns.val[tail.val]? = some v := ⟨_,List.getElem?_eq_getElem head.joint.here⟩
    obtain ⟨z,at'⟩ : ∃ z, a.patterns.val[form.shared.val]? = some z := ⟨_,List.getElem?_eq_getElem head.shared.here⟩
    obtain ⟨xs,walk,_⟩ := home1.shelf.finite v (List.mem_of_getElem? read)
    obtain ⟨ys,walk2,_⟩ := home1.shelf.finite z (List.mem_of_getElem? at')
    dsimp only
    step with names_runs own1 bare.own home1.names (by omega) as ⟨mine,ws,pool⟩
    step with bound_runs world1 owner1 pool.table home1.names (by omega) read walk form.head as ⟨ahead,few1,all1⟩
    step with items_low head.shared.here as ⟨sl,_,_,_⟩
    step with bound_runs world1 owner1 pool.table home1.names (by omega) at' walk2 (Slice.len sl) as
      ⟨within,few2,all2⟩
    step with copy_runs own1 as ⟨items,same⟩
    have done : ∀ {loop1 loop2}, Copies loop1 → Copies loop2 → ∀ (u : alloc.vec.Vec graph.Pattern) b1,
        u.val = v.val.take form.head.val →
        joined loop1 loop2 eq y a s form ahead within items u b1 ⦃ l y h =>
          Composed g M N H ns S (4 * g.patterns.val.length + 8) (n+5) l y h ⦄ := by
      intro loop1 loop2 copy1 copy2 u b1 cut
      refine WP.spec_mono (joined_runs world1 home1 tables copy1 copy2 head.shared own1 bare few same
        (by rw [cut]; exact head.bare v read) (by
          rw [cut]
          exact fun p mem => home1.names v (List.mem_of_getElem? read) p (List.mem_of_mem_take mem))
        (by rw [cut,List.length_take]; omega) ahead within all1 all2 few2 (by omega) wide (by omega) b1) ?_
      rintro ⟨l,y2,h⟩ out
      exact ⟨adds.trans out.adds,out.home,out.lists.trans (by omega),out.here,out.bounded⟩
    refine WP.spec_bind (blank_runs items) ?_
    intro b _
    by_cases empty : b = true
    · rw [ite_eq_left empty]
      refine WP.spec_bind (blank_runs ahead) ?_
      intro b1 _
      by_cases none' : b1 = true
      · rw [ite_eq_left none']
        refine WP.spec_bind (blank_runs within) ?_
        intro b2 _
        by_cases free : b2 = true
        · rw [ite_eq_left free]
          exact returns rfl ⟨adds,home1,by omega,head.joint.here,fun _ K _ le _ =>
            ⟨head.joint.mono le,tables.mono le (by omega)⟩⟩
        · rw [ite_eq_right free]
          refine WP.spec_bind (before_runs read form.head) ?_
          intro u cut
          exact done copies0 copies1 u b1 cut
      · rw [ite_eq_right none']
        refine WP.spec_bind (before_runs read form.head) ?_
        intro u cut
        exact done copies2 copies3 u b1 cut
    · rw [ite_eq_right empty]
      refine WP.spec_bind (before_runs read form.head) ?_
      intro u cut
      refine WP.spec_bind (blank_runs ahead) ?_
      intro b1 _
      exact done copies4 copies5 u b1 cut

end RustM4.Configured.SourceReplaying
