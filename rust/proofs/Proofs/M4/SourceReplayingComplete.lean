import Proofs.M4.SourceReplayingCompose

/-! The completed list of one body. Its length is charged, so it stays below
`H` while the meter is clean. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h a b : graph.Graph} {M N H L n c k : Nat} {ns : List Nat} {S : catalog.Key → Prop} {ps qs xs ys : List graph.Pattern}
  {l : graph.Patterns} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}
  {x y : signature.lists.Lists} {v w : alloc.vec.Vec graph.Pattern} {eq : signature.Equation} {m u : budget.Meter}

/-- What one completed list leaves. -/
structure Finished (g : graph.Graph) (M N H : Nat) (ns : List Nat) (S : catalog.Key → Prop) (c k : Nat) (m : budget.Meter)
    (a : signature.Answer) (y : signature.lists.Lists) (h : graph.Graph) (u : budget.Meter) : Prop where
  adds : Adds g h
  home : Worded h M N ns
  lists : h.patterns.val.length ≤ c
  stored : Shelved h a
  later : Later m u
  tables : ∃ K, H ≤ K ∧ Listing h N K S y k ∧ Joint h N K a.patterns ∧ (u.failure = none → K = H)

private theorem pair_runs (a b : Usize) : scope.pair a b ⦃ k => k.symbols.val.length = 2 ⦄ := by
  unfold scope.pair
  refine via (fun k : catalog.Key => k.symbols.val = []) ?_ ?_
  · unfold catalog.Key.new; exact returns rfl rfl
  intro k blank
  have room := RustM2.room
  obtain ⟨v,run,eq⟩ := RustM2.push k.symbols a (by rw [blank]; simp only [List.length_nil]; omega)
  rw [run,bind_ok]
  obtain ⟨w,run2,eq2⟩ := RustM2.push v b (by rw [eq,blank]; simp; omega)
  rw [run2,bind_ok]
  exact returns rfl (by show w.val.length = 2; rw [eq2,eq,blank]; simp)

private theorem complete_loop : ∀ (xs : List signature.lists.Lift) (it : core.slice.iter.Iter signature.lists.Lift)
    (k : catalog.Key), Rest it xs → k.symbols.val.length + 2 * xs.length ≤ Usize.max →
      signature.lists.Lists.complete_loop it k ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it k rest _
    rw [signature.lists.Lists.complete_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons x xs ih =>
    intro it k rest size
    simp only [List.length_cons] at size
    obtain ⟨j,next,after⟩ := more rest
    rw [signature.lists.Lists.complete_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨v,run,eq⟩ := RustM2.push k.symbols x.read (by omega)
    rw [run,bind_ok]
    obtain ⟨w,run2,eq2⟩ := RustM2.push v x.list (by rw [eq]; simp; omega)
    rw [run2,bind_ok]
    exact ih j {k with symbols := w} after (by show w.val.length + _ ≤ _; rw [eq2,eq]; simp; omega)

theorem answered (low : l.val < a.patterns.val.length) :
    signature.shapes.answer a l ⦃ x => x.joined = l ∧ x.patterns = l ⦄ := by
  unfold signature.shapes.answer
  step with requires_low low as ⟨b⟩

theorem Composed.wider (e : Composed g M N H ns S c k l y h) (le : c ≤ n) : Composed g M N H ns S n k l y h :=
  ⟨e.adds,e.home,e.lists.trans le,e.here,e.bounded⟩

theorem twins_trans (one : List.Forall₂ Twin ps qs) : ∀ {rs}, List.Forall₂ Twin qs rs → List.Forall₂ Twin ps rs := by
  induction one with
  | nil => intro rs two; cases two; exact .nil
  | cons a _ ih =>
    intro rs two
    cases two with
    | cons b rest => exact .cons (a.trans b) (ih rest)

/-- A copy of a composed list. -/
theorem Composed.copied (e : Composed g M N H ns S c k l y h) (read : h.patterns.val[l.val]? = some v)
    (program : a = {h with patterns := a.patterns}) (stored : a.patterns.val = h.patterns.val ++ [w])
    (same : List.Forall₂ Twin v.val w.val) {p : graph.Patterns} (place : p.val = h.patterns.val.length) :
    Composed g M N H ns S (c+1) k p y a := by
  obtain ⟨xs,walk,small⟩ := e.home.shelf.finite v (List.mem_of_getElem? read)
  obtain ⟨ys,walk',size⟩ := copied_walk walk same
  have adds : Adds h a := ⟨program,by rw [stored]; exact List.prefix_append ..⟩
  obtain ⟨_,home⟩ := e.home.more program stored (adds.expansion walk') (by omega)
    ((e.home.names v (List.mem_of_getElem? read)).twin same)
  have at' : a.patterns.val[p.val]? = some w := by rw [stored,place]; simp
  have lists := e.lists
  refine ⟨e.adds.trans adds,home,by rw [stored]; simp; omega,(List.getElem?_eq_some_iff.mp at').1,
    fun u K hit le less => ?_⟩
  cases Option.some.inj (at'.symm.trans hit)
  obtain ⟨joint,tables⟩ := e.bounded v K read le (by rw [same.length_eq]; exact less)
  exact ⟨(joint.adds e.home.shelf adds).alike home.shelf (adds.kept read) at' (.twins same),
    tables.adds e.home.shelf adds⟩

/-- The last list of a program was changed in its place. -/
theorem eased_last {p : graph.Patterns} (eased : Eased b p.val w h) (stored : b.patterns.val = a.patterns.val ++ [w])
    (place : p.val = a.patterns.val.length) :
    ∃ r, h.patterns.val = a.patterns.val ++ [r] ∧ List.Forall₂ Twin w.val r.val := by
  obtain ⟨r,last,twins⟩ := eased.twins
  have count := eased.count
  refine ⟨r,List.ext_getElem? fun i => ?_,twins⟩
  by_cases low : i < a.patterns.val.length
  · have old : b.patterns.val[i]? = a.patterns.val[i]? := by rw [stored,List.getElem?_append_left low]
    rw [List.getElem?_append_left low,← old]
    obtain ⟨q,hit⟩ : ∃ q, b.patterns.val[i]? = some q :=
      ⟨_,List.getElem?_eq_getElem (by rw [stored]; simp; omega)⟩
    rw [hit]
    exact eased.kept i q (by omega) hit
  · by_cases here : i = a.patterns.val.length
    · subst here
      rw [← place,last,place]
      simp
    · rw [List.getElem?_eq_none_iff.mpr (by rw [count,stored]; simp; omega),
        List.getElem?_eq_none_iff.mpr (by simp; omega)]

/-- A list that is repaired after a violation is a new list. -/
theorem recovered_runs (read : a.patterns.val[l.val]? = some v) (room : a.patterns.val.length < Usize.max) :
    signature.shapes.recovered a l ⦃ p b => ∃ w, b = {a with patterns := b.patterns} ∧
      b.patterns.val = a.patterns.val ++ [w] ∧ List.Forall₂ Twin v.val w.val ∧ p.val = a.patterns.val.length ⦄ := by
  unfold signature.shapes.recovered
  step with copy_runs read as ⟨z,eq⟩
  step with signature_runs a z room as ⟨p,b,laid⟩
  obtain ⟨w,stored,twins⟩ := laid.added
  have at' : b.patterns.val[p.val]? = some w := by rw [stored,laid.place]; simp
  step with recover_runs at' as ⟨d,eased⟩
  obtain ⟨r,last,twins'⟩ := eased_last eased stored laid.place
  exact ⟨r,by rw [eased.program,laid.program],last,by rw [← eq]; exact twins_trans twins twins',laid.place⟩

/-- One completed list returns. Its tables stay below `H` while the meter is clean. -/
theorem complete_runs (world : World g s f t R) (home : Worded g M N ns) (e : Listing g N H S x n)
    (owner : eq.owner.val < g.bodies.val.length) {o : alloc.vec.Vec graph.Pattern}
    (own : g.patterns.val[eq.own.val]? = some o) (bare : Bare o.val) (few : o.val.length ≤ L)
    (big : L + 2 * H + N + (4 * g.patterns.val.length + 10) ≤ M) (wide : 4 * M + 4 ≤ Usize.max)
    (room : n + 6 < Usize.max) (lifts : Slice signature.lists.Lift)
    (low : ∀ z ∈ lifts.val, z.list.val < g.patterns.val.length) (keys : 2 * lifts.val.length + 2 ≤ Usize.max)
    (cap : m.max_storage.val ≤ H) :
    katlang_kernel.signature.lists.Lists.complete x g s eq lifts m ⦃ a y h u =>
      Finished g M N H ns S (4 * g.patterns.val.length + 10) (n+7) m a y h u ⦄ := by
  unfold katlang_kernel.signature.lists.Lists.complete
  dsimp only
  step with pair_runs as ⟨key,size⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine WP.spec_bind (complete_loop lifts.val _ key (rest_start lifts) (by omega)) ?_
  intro key1 _
  step with e.facts.found key1 as ⟨known,all,_⟩
  cases known with
  | some a =>
    obtain ⟨stored,joint⟩ := all a rfl
    exact returns rfl ⟨.refl g,home,by omega,stored,.refl m,H,le_rfl,e.mono le_rfl (by omega),joint,fun _ => rfl⟩
  | none =>
    dsimp only
    refine WP.spec_bind (compose_runs world home e owner own bare few (by omega) wide (by omega) lifts low) ?_
    rintro ⟨list,y,a⟩ done
    simp only [uncurry_apply_pair] at done ⊢
    obtain ⟨v,read⟩ : ∃ v, a.patterns.val[list.val]? = some v := ⟨_,List.getElem?_eq_getElem done.here⟩
    have count := done.lists
    -- A list of its own for a body that lifts nothing.
    refine via (fun z => Composed g M N H ns S (4 * g.patterns.val.length + 9) (n+5) z.2.2 z.1 z.2.1) ?_ ?_
    · have same9 := done.wider (n := 4 * g.patterns.val.length + 9) (by omega)
      split
      · exact returns (x := (y,a,list)) rfl same9
      step with items_low done.here as ⟨s1,_,_,_⟩
      step with emptiness as ⟨b⟩
      split
      · simp only [bind_ok,uncurry_apply_pair]
        exact returns (x := (y,a,list)) rfl same9
      step with copy_runs read as ⟨z,same⟩
      step with signature_runs a z (by omega) as ⟨copy,laid⟩
      obtain ⟨p,b⟩ := copy
      simp only [bind_ok,uncurry_apply_pair] at laid ⊢
      obtain ⟨w,stored,twins⟩ := laid.added
      rw [same] at twins
      exact returns (x := (y,b,p)) rfl (done.copied read laid.program stored twins laid.place)
    rintro ⟨y2,a2,list1⟩ next
    simp only [uncurry_apply_pair] at next ⊢
    obtain ⟨v1,read1⟩ : ∃ v, a2.patterns.val[list1.val]? = some v := ⟨_,List.getElem?_eq_getElem next.here⟩
    obtain ⟨joint,tables⟩ := next.bounded v1 (max H v1.val.length) read1 (by omega) (by omega)
    have count2 := next.lists
    have size1 : v1.val.length ≤ M := by
      obtain ⟨xs,walk,small⟩ := next.home.shelf.finite v1 (List.mem_of_getElem? read1)
      exact (walk_long walk).trans small
    step with answered next.here as ⟨fact,j1,j2⟩
    refine via (fun z : signature.lists.Lists × graph.Graph × signature.Answer => Adds g z.2.1 ∧ Worded z.2.1 M N ns ∧
      z.2.1.patterns.val.length ≤ 4 * g.patterns.val.length + 10 ∧
      Listing z.2.1 N (max H v1.val.length) S z.1 (n+6) ∧ Shelved z.2.1 z.2.2 ∧
      Joint z.2.1 N (max H v1.val.length) z.2.2.patterns ∧
      ∃ w, z.2.1.patterns.val[z.2.2.patterns.val]? = some w ∧ w.val.length = v1.val.length) ?_ ?_
    · have plain : Shelved a2 fact := ⟨by rw [j1]; exact next.here,by rw [j2]; exact next.here⟩
      have flat : Joint a2 N (max H v1.val.length) fact.patterns := by rw [j2]; exact joint
      split
      · step with violation_runs next.home.shelf read1 (by omega) as ⟨o1⟩
        cases o1 with
        | none =>
          simp only [Option.isSome_none,Bool.false_eq_true,ite_false,bind_ok,uncurry_apply_pair]
          exact returns rfl ⟨next.adds,next.home,by show a2.patterns.val.length ≤ _; omega,
            tables.mono le_rfl (by omega),plain,flat,v1,by
            show a2.patterns.val[fact.patterns.val]? = _
            rw [j2]; exact read1,rfl⟩
        | some o1 =>
          simp only [Option.isSome_some,ite_true]
          step with recovered_runs read1 (by omega) as ⟨fixed,w,program,stored,twins,place⟩
          obtain ⟨valid,a3⟩ := fixed
          simp only [uncurry_apply_pair] at program stored place ⊢
          have more := next.copied read1 program stored twins place
          have at' : a3.patterns.val[valid.val]? = some w := by rw [stored,place]; simp
          have long := twins.length_eq
          obtain ⟨joint3,tables3⟩ := more.bounded w (max H v1.val.length) at' (by omega) (by omega)
          step with flat_runs tables3 more.home.shelf (by omega) at' joint3 (by omega) as ⟨res,after,w2,at2,alike⟩
          obtain ⟨p1,y4⟩ := res
          simp only [uncurry_apply_pair] at after at2 ⊢
          step with requires_low (List.getElem?_eq_some_iff.mp at2).1 as ⟨b2⟩
          have count3 := more.lists
          have adds3 : Adds a2 a3 := ⟨program,by rw [stored]; exact List.prefix_append ..⟩
          exact ⟨more.adds,more.home,by show a3.patterns.val.length ≤ _; omega,after,⟨(plain.adds adds3).1,(List.getElem?_eq_some_iff.mp at2).1⟩,
            joint3.alike more.home.shelf at' at2 alike,w2,at2,by rw [← alike.size,← long]⟩
      · exact returns rfl ⟨next.adds,next.home,by show a2.patterns.val.length ≤ _; omega,
          tables.mono le_rfl (by omega),plain,flat,v1,by
          show a2.patterns.val[fact.patterns.val]? = _
          rw [j2]; exact read1,rfl⟩
    rintro ⟨y3,a3,fact1⟩ ⟨adds3,home3,count3,tables3,stored3,joint3,w,read3,long⟩
    simp only [uncurry_apply_pair] at adds3 home3 count3 tables3 stored3 joint3 read3 ⊢
    step with items_low stored3.2 as ⟨s3,w3,found3,eq3⟩
    cases Option.some.inj (read3.symm.trans found3)
    simp only [lift,bind_ok]
    refine WP.spec_bind (allocate_runs m _) ?_
    rintro ⟨b,u⟩ ⟨later,paid,late⟩
    simp only [uncurry_apply_pair] at later paid late ⊢
    cases b with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      exact returns rfl ⟨adds3,home3,count3,stored3,later,max H v1.val.length,by omega,tables3.mono le_rfl (by omega),joint3,
        fun clean => absurd clean (late rfl)⟩
    | true =>
      simp only [ite_true]
      obtain ⟨clean,charged,top⟩ := paid rfl
      have charge : (core.num.Usize.saturating_add (Slice.len s3) 1#usize).val = v1.val.length + 1 := by
        have one : (1#usize).val = 1 := rfl
        have len : (Slice.len s3).val = v1.val.length := by
          have : (Slice.len s3).val = s3.val.length := by simp
          rw [this,eq3,long]
        have sum := RustM3.add_val (Slice.len s3) 1#usize (by rw [len,one]; omega)
        rw [sum,len,one]
      have fits : v1.val.length + 1 ≤ H := by
        have := top (by rw [charge]; omega)
        rw [charge] at charged
        omega
      have equal : max H v1.val.length = H := by omega
      rw [equal] at tables3 joint3
      have last := tables3.mono (m := n + 6 + 1) le_rfl (by omega)
      step with tables3.facts.noted key1 (x := fact1) ⟨stored3,joint3⟩ (by omega) as ⟨t1,facts,_,_⟩
      exact ⟨adds3,home3,count3,stored3,later,H,le_rfl,
        ⟨last.forms,last.contents,last.merged,last.parts,last.views,facts⟩,joint3,fun _ => rfl⟩

end RustM4.Configured.SourceReplaying
