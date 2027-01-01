import Proofs.M4.SourceScheduledRewritingWalks

/-! A forwarded call: which parameters the owner supplies, which are missing,
and the call itself. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution (truly)
open Patterns (Expansion Contents child Ready)

variable {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map} {n : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j d z e : Nat} {t : rewrite.Rewrites}
  {w : rewrite.Builder} {ps : graph.Patterns} {s : signature.Selection} {sc : scope.Scopes}
  {used : graph.Instance → Prop} {id : graph.Instance} {a : graph.Pattern}

theorem into_runs {α : Type} (xs : alloc.vec.Vec α) :
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      (alloc.vec.Vec.deref xs) ⦃ it => Rest it xs.val ⦄ := by
  refine returns (x := ⟨alloc.vec.Vec.deref xs,0⟩) rfl ?_
  simpa only [deref_val] using rest_start (alloc.vec.Vec.deref xs)

theorem empty_ends (xs : Slice graph.Pattern) : ∃ b, core.slice.Slice.is_empty xs = .ok b := by
  unfold core.slice.Slice.is_empty
  exact ⟨_,rfl⟩

/-- The own names and shapes of a body. -/
structure Shaped (own : rewrite.forward.Contract) (z : Nat) : Prop where
  captures : Short own.captures z
  shapes : Few own.shapes z

private theorem contract_loop (lists : Reads h g) (fit : 536870914 ≤ Usize.max) :
    ∀ (xs : List graph.Pattern) (it : core.slice.iter.Iter graph.Pattern)
      (l : scope.Index rewrite.Source) (q : catalog.Catalog) (z : Nat), Rest it xs →
      (∀ p ∈ xs, Kid h p) → Short l z → Few q z → z + xs.length < Usize.max →
      rewrite.forward.Contract.new_loop it g id l q ⦃ l' q' => ∃ z', Short l' z' ∧ Few q' z' ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it l q z pending _ one two _
    rw [rewrite.forward.Contract.new_loop.eq_def,exhausted pending,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨z,one,two⟩
  | cons a xs ih =>
    intro it l q z pending kids one two room
    obtain ⟨j,get,rest⟩ := RustM2.more pending
    simp only [List.length_cons] at room
    rw [rewrite.forward.Contract.new_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    have later := fun p hit => kids p (List.mem_cons_of_mem _ hit)
    have shape : (do
        let k ← rewrite.forward.describe g a
        let (_,shapes1) ← catalog.Catalog.intern q k
        rewrite.forward.Contract.new_loop j g id l shapes1) ⦃ l' q' => ∃ z', Short l' z' ∧
          Few q' z' ⦄ := by
      obtain ⟨key,run,_⟩ := finishes (describe_runs lists (kids a List.mem_cons_self) fit)
      rw [run,bind_ok]
      obtain ⟨⟨_,q1⟩,run,few⟩ := finishes (two.intern key (by omega))
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      exact ih j l q1 (z+1) rest later (one.more (Nat.le_succ z)) few (by omega)
    cases kind : a.kind with
    | Bind b1 =>
      dsimp only
      obtain ⟨⟨_,l1⟩,run,few,_⟩ := finishes (one.insert b1.name 0#usize ⟨id,b1.mode⟩ (by omega))
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      exact ih j l1 q (z+1) rest later few (two.more (Nat.le_succ z)) (by omega)
    | _ => exact shape

theorem contract_runs (lists : Reads h g) (q : Reaches h sc used) (mine : used id)
    (low : id.val < h.bodies.val.length) (fit : 536870914 ≤ Usize.max) :
    rewrite.forward.Contract.new g sc id ⦃ own => ∃ z, Shaped own z ⦄ := by
  unfold rewrite.forward.Contract.new
  obtain ⟨l,run,one⟩ := finishes (Short.new rewrite.Source)
  obtain ⟨q1,run',two⟩ := finishes Few.new
  obtain ⟨v,read,here⟩ := q.level low
  obtain ⟨w,_,mem,items⟩ := lists.items (q.signed id mine v read)
  obtain ⟨it,iter,rest⟩ := finishes (into_runs w)
  rw [run,bind_ok,run',bind_ok,here,bind_ok,items,bind_ok,iter,bind_ok]
  have := lists.lists.short mem
  obtain ⟨⟨l',q'⟩,run,z,a,b⟩ := finishes (contract_loop (id := id) lists fit _ it l q1 0 rest
    (lists.lists.kids mem) one two (by omega))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  exact returns rfl ⟨z,a,b⟩

theorem verdict_runs (note : Noted p t z) (q : Reaches h sc used) (lists : Reads h g)
    (low : id.val < h.bodies.val.length) (kid : Kid h a) (fit : 536870914 ≤ Usize.max)
    {own : rewrite.forward.Contract} (mine : Shaped own e) :
    rewrite.forward.Rewrites.verdict t g sc own id a ⦃ _o => True ⦄ := by
  have shape : (do
      let k ← rewrite.forward.describe g a
      let o ← catalog.Catalog.find own.shapes k
      let b := core.option.Option.is_some o
      if b
      then Result.ok rewrite.forward.Verdict.Structure
      else
        let b1 ← rewrite.forward.Rewrites.any_bound t g sc id a
        Result.ok (rewrite.forward.Verdict.Missing b1)) ⦃ _o => True ⦄ := by
    obtain ⟨key,run,_⟩ := finishes (describe_runs lists kid fit)
    obtain ⟨o,run',_⟩ := finishes (mine.shapes.find key)
    rw [run,bind_ok,run',bind_ok]
    dsimp only
    split
    · exact returns rfl trivial
    · obtain ⟨b,run,_⟩ := finishes (any_runs note q lists low kid)
      rw [run,bind_ok]
      exact returns rfl trivial
  unfold rewrite.forward.Rewrites.verdict
  cases kind : a.kind with
  | Bind b1 =>
    dsimp only
    unfold rewrite.forward.Contract.capture
    obtain ⟨o,run,_⟩ := finishes (mine.captures.get b1.name 0#usize)
    dsimp only
    rw [run,bind_ok]
    cases o with
    | some v => exact returns rfl trivial
    | none =>
      obtain ⟨o,run,_⟩ := finishes (q.binding id low b1.name)
      dsimp only
      rw [run,bind_ok]
      split
      · exact returns rfl trivial
      · obtain ⟨o,run,_⟩ := finishes (binding_ends note q low b1.name)
        rw [run,bind_ok]
        cases o with
        | some v => exact returns rfl trivial
        | none =>
          dsimp only
          refine via (fun _ => True) (by cases b1.mode <;> exact returns rfl trivial) fun c _ => ?_
          split <;> exact returns rfl trivial
  | _ => exact shape

/-! ## The names of an ordinary parent -/

private theorem plain_loop (items : Slice graph.Pattern) (few : items.val.length ≤ 268435456)
    (fit : 536870914 ≤ Usize.max) : ∀ (n : Nat) (m : budget.Meter) (plain : Bool) (i : Usize),
    i.val + n = items.val.length →
    rewrite.forward.Rewrites.ordinary_loop0 m items plain i ⦃ _o _b => True ⦄ := by
  intro n
  induction n with
  | zero =>
    intro m plain i at_
    rw [rewrite.forward.Rewrites.ordinary_loop0.eq_def]
    split
    · simp only [fetch,bind_ok]
      rw [List.getElem?_eq_none (by omega)]
      exact returns rfl trivial
    · exact returns rfl trivial
  | succ n ih =>
    intro m plain i at_
    rw [rewrite.forward.Rewrites.ordinary_loop0.eq_def]
    split
    · simp only [fetch,bind_ok]
      rw [List.getElem?_eq_getElem (by omega : i.val < items.val.length)]
      obtain ⟨b,m1,run⟩ := spend_ends m 1#usize
      dsimp only
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      refine via (fun _ => True) ?_ ?_
      · split
        · split
          · refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun c _ => ?_
            refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun c _ => ?_
            exact returns rfl trivial
          all_goals exact returns rfl trivial
        · exact returns rfl trivial
      rintro ⟨m2,p1⟩ _
      simp only [uncurry_apply_pair,lift,bind_ok]
      refine ih m2 p1 _ ?_
      rw [Structural.saturated]
      simp only [UScalar.ofNatCore_val_eq]
      omega
    · exact returns rfl trivial

private theorem names_loop (q : Reaches h sc used) (low : id.val < h.bodies.val.length)
    (items : Slice graph.Pattern) (few : items.val.length ≤ 268435456)
    (room : z + 268435456 ≤ Usize.max) (fit : 536870914 ≤ Usize.max) :
    ∀ (n : Nat) (v : alloc.vec.Vec rewrite.forward.Omission) (m : budget.Meter) (i : Usize)
      (l : scope.Index Unit), i.val + n = items.val.length → v.val.length ≤ z + i.val →
      Short l i.val → WP.spec (rewrite.forward.Rewrites.ordinary_loop1 v sc id m items i l)
        fun r => r.1.val.length ≤ z + items.val.length ∧ Aligned r.2.2.2.2.2.2.2.2.2.2.2 := by
  intro n
  induction n with
  | zero =>
    intro v m i l at_ size few'
    rw [rewrite.forward.Rewrites.ordinary_loop1.eq_def]
    dsimp only
    split
    · simp only [fetch,bind_ok]
      rw [List.getElem?_eq_none (by omega)]
      exact returns rfl ⟨by dsimp only; omega,few'.aligned⟩
    · exact returns rfl ⟨by dsimp only; omega,few'.aligned⟩
  | succ n ih =>
    intro v m i l at_ size few'
    rw [rewrite.forward.Rewrites.ordinary_loop1.eq_def]
    dsimp only
    split
    · simp only [fetch,bind_ok]
      rw [List.getElem?_eq_getElem (by omega : i.val < items.val.length)]
      dsimp only
      have next : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
        rw [Structural.saturated]
        simp only [UScalar.ofNatCore_val_eq]
        omega
      refine via (fun r : alloc.vec.Vec rewrite.forward.Omission × budget.Meter × scope.Index Unit =>
        r.1.val.length ≤ z + i.val + 1 ∧ Short r.2.2 (i.val+1)) ?_ ?_
      · have keep := returns (x := (v,m,l)) rfl (P := fun r : alloc.vec.Vec rewrite.forward.Omission ×
          budget.Meter × scope.Index Unit => r.1.val.length ≤ z + i.val + 1 ∧
            Short r.2.2 (i.val+1)) ⟨by dsimp only; omega,few'.more (Nat.le_succ _)⟩
        split
        · rename_i b1 _
          obtain ⟨o,run,_⟩ := finishes (few'.get b1.name 0#usize)
          rw [run,bind_ok]
          split
          · obtain ⟨o,run,_⟩ := finishes (q.select id low b1.name)
            rw [run,bind_ok]
            refine via (fun _ => True) (by
              split
              · exact returns rfl trivial
              · split <;> exact returns rfl trivial) fun c _ => ?_
            split
            · exact keep
            · obtain ⟨b2,m1,run⟩ := allocate_ends m 4#usize
              rw [run,bind_ok]
              simp only [uncurry_apply_pair]
              split
              · obtain ⟨⟨_,l1⟩,run,few1,_⟩ := finishes (few'.insert b1.name 0#usize () (by omega))
                obtain ⟨v1,push,eq⟩ := RustM2.push v
                  (⟨i,false,some b1.name⟩ : rewrite.forward.Omission) (by omega)
                rw [run,bind_ok]
                simp only [uncurry_apply_pair]
                rw [push]
                simp only [bind_ok,uncurry_apply_pair]
                exact returns rfl ⟨by dsimp only; simp [eq]; omega,few1⟩
              · simp only [bind_ok,uncurry_apply_pair]
                exact returns rfl ⟨by dsimp only; omega,few'.more (Nat.le_succ _)⟩
          · exact keep
        all_goals exact keep
      rintro ⟨v1,m1,l1⟩ ⟨size1,few1⟩
      simp only [uncurry_apply_pair,lift,bind_ok]
      exact ih v1 m1 _ l1 (by rw [next]; omega) (by rw [next]; exact size1) (by rw [next]; exact few1)
    · exact returns rfl ⟨by dsimp only; omega,few'.aligned⟩

/-- The omissions grow only. -/
theorem Noted.omit (note : Noted p t z) {v : alloc.vec.Vec rewrite.forward.Omission} (le : z ≤ d)
    (size : v.val.length ≤ d) : Noted p {t with omissions := v} d := by
  have up := note.move (.refl p) le
  exact ⟨up.lifted,up.ordinary,up.arranged,up.calls,up.applications,up.issues,size⟩

theorem Noted.issue (note : Noted p t z) (room : z < Usize.max) {f : rewrite.forward.Fault}
    (ok : Faulted p f) : ∃ v, alloc.vec.Vec.push t.issues f = .ok v ∧
      Noted p {t with issues := v} (z+1) := by
  have up := note.move (.refl p) (Nat.le_succ z)
  have size := note.issues.1
  obtain ⟨v,push,eq⟩ := RustM2.push t.issues f (by omega)
  refine ⟨v,push,up.lifted,up.ordinary,up.arranged,up.calls,up.applications,⟨by
    change v.val.length ≤ _
    simp [eq]; omega,fun a hit => ?_⟩,up.omissions⟩
  change a ∈ v.val at hit
  rw [eq,List.mem_append,List.mem_singleton] at hit
  rcases hit with hit | rfl
  · exact note.issues.2 a hit
  · exact ok

theorem Noted.apply (note : Noted p t z) (room : z < Usize.max) {f : rewrite.Application}
    (ok : Logged p f) : ∃ v, alloc.vec.Vec.push t.applications f = .ok v ∧
      Noted p {t with applications := v} (z+1) := by
  have up := note.move (.refl p) (Nat.le_succ z)
  have size := note.applications.1
  obtain ⟨v,push,eq⟩ := RustM2.push t.applications f (by omega)
  refine ⟨v,push,up.lifted,up.ordinary,up.arranged,up.calls,⟨by
    change v.val.length ≤ _
    simp [eq]; omega,fun a hit => ?_⟩,up.issues,up.omissions⟩
  change a ∈ v.val at hit
  rw [eq,List.mem_append,List.mem_singleton] at hit
  rcases hit with hit | rfl
  · exact note.applications.2 a hit
  · exact ok

theorem ordinary_runs (note : Noted p t z) (q : Reaches h sc used) (lists : Reads h g)
    (low : id.val < h.bodies.val.length) (inside : ps.val < h.patterns.val.length)
    (room : z + 268435457 ≤ Usize.max) (fit : 536870914 ≤ Usize.max) (m : budget.Meter) :
    rewrite.forward.Rewrites.ordinary t g sc id ps m ⦃ t' _m => Noted p t' (z + 268435457) ∧
      t'.issues = t.issues ⦄ := by
  unfold rewrite.forward.Rewrites.ordinary
  obtain ⟨w,_,mem,run⟩ := lists.items inside
  have few := lists.lists.short mem
  rw [run,bind_ok]
  obtain ⟨⟨m1,plain⟩,run,_⟩ := finishes (plain_loop (alloc.vec.Vec.deref w)
    (by simpa using few) fit _ m true 0#usize (by simp; rfl))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have keep : Noted p t (z + 268435457) := note.move (.refl p) (by omega)
  split
  · obtain ⟨b,m2,run⟩ := allocate_ends m1 6#usize
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · obtain ⟨l,run,short⟩ := finishes (Short.new Unit)
      rw [run,bind_ok]
      obtain ⟨⟨v,i,i1,i2,i3,i4,i5,i6,i7,o,o1,l1⟩,run,size,aligned⟩ := finishes
        (names_loop (z := z) q low (alloc.vec.Vec.deref w) (by simpa using few) (by omega) fit _
          t.omissions m2 0#usize l (by simp; rfl) (by simpa using note.omissions) (by simpa using short))
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      have size' : v.val.length ≤ z + 268435457 := by
        simp only [deref_val] at size
        omega
      have base := note.omit (v := v) (d := z + 268435457) (by omega) size'
      split
      · exact returns rfl ⟨base,rfl⟩
      · obtain ⟨⟨_,l2⟩,run,few2,known⟩ := finishes (note.ordinary.1.insert id ps
          (⟨alloc.vec.Vec.len t.omissions,alloc.vec.Vec.len v,l1⟩ : rewrite.forward.Ordinary) (by omega))
        rw [run,bind_ok]
        simp only [uncurry_apply_pair]
        refine returns rfl ⟨⟨base.lifted,⟨few2.more (by omega),fun a hit => ?_⟩,base.arranged,
          base.calls,base.applications,base.issues,base.omissions⟩,rfl⟩
        rcases known a hit with old | rfl
        · exact note.ordinary.2 a old
        · exact aligned
    · exact returns rfl ⟨keep,rfl⟩
  · exact returns rfl ⟨keep,rfl⟩

theorem remaining_loop (items : Slice graph.Pattern) (few : items.val.length ≤ 268435456)
    (fit : 536870914 ≤ Usize.max) {i i1 : Usize} {names : scope.Index Unit} (aligned : Aligned names) :
    ∀ (n : Nat) (m : budget.Meter) (seen : scope.Index Unit) (count j : Usize),
      j.val + n = items.val.length → Short seen j.val →
      rewrite.forward.Ordinary.remaining_loop i i1 names items m seen count j ⦃ _o _m => True ⦄ := by
  intro n
  induction n with
  | zero =>
    intro m seen count j at_ _
    rw [rewrite.forward.Ordinary.remaining_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    exact returns rfl trivial
  | succ n ih =>
    intro m seen count j at_ short
    rw [rewrite.forward.Ordinary.remaining_loop.eq_def]
    dsimp only
    split
    · split
      · obtain ⟨b1,m1,run⟩ := spend_ends m 1#usize
        rw [run,bind_ok]
        simp only [uncurry_apply_pair]
        have next : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 := by
          rw [Structural.saturated]
          simp only [UScalar.ofNatCore_val_eq]
          omega
        refine via (fun r : budget.Meter × scope.Index Unit × Usize => Short r.2.1 (j.val+1)) ?_ ?_
        · split
          · simp only [fetch,bind_ok]
            rw [List.getElem?_eq_getElem (by omega : j.val < items.val.length)]
            dsimp only
            unfold rewrite.forward.Ordinary.supplied
            have keep : Short seen (j.val+1) := short.more (Nat.le_succ _)
            refine via (fun r : Bool × scope.Index Unit => Short r.2 (j.val+1)) ?_ ?_
            · split
              · rename_i b2 _
                dsimp only
                obtain ⟨o,run,_⟩ := finishes (index_runs aligned b2.name 0#usize)
                rw [run,bind_ok]
                split
                · obtain ⟨⟨f,l⟩,run,few1,_⟩ := finishes (short.insert b2.name 0#usize () (by omega))
                  exact returns run few1
                · exact returns rfl keep
              all_goals exact returns rfl keep
            rintro ⟨b2,l⟩ few1
            simp only [uncurry_apply_pair]
            refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun c _ => ?_
            exact returns rfl few1
          · exact returns rfl (short.more (Nat.le_succ _))
        rintro ⟨m2,l,count1⟩ few1
        simp only [uncurry_apply_pair,lift,bind_ok]
        exact ih m2 l count1 _ (by rw [next]; omega) (by rw [next]; exact few1)
      · exact returns rfl trivial
    · exact returns rfl trivial

theorem flat_loop (items : Slice graph.Pattern) (few : items.val.length ≤ 268435456)
    (fit : 536870914 ≤ Usize.max) : ∀ (n : Nat) (flat : Bool) (i : Usize),
    i.val + n = items.val.length →
    rewrite.forward.Rewrites.refused_ordinary_loop items flat i ⦃ _o => True ⦄ := by
  intro n
  induction n with
  | zero =>
    intro flat i at_
    rw [rewrite.forward.Rewrites.refused_ordinary_loop.eq_def]
    split
    · simp only [fetch,bind_ok]
      rw [List.getElem?_eq_none (by omega)]
      exact returns rfl trivial
    · exact returns rfl trivial
  | succ n ih =>
    intro flat i at_
    rw [rewrite.forward.Rewrites.refused_ordinary_loop.eq_def]
    split
    · simp only [fetch,bind_ok]
      rw [List.getElem?_eq_getElem (by omega : i.val < items.val.length)]
      dsimp only
      refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun c _ => ?_
      simp only [lift,bind_ok]
      refine ih c _ ?_
      rw [Structural.saturated]
      simp only [UScalar.ofNatCore_val_eq]
      omega
    · exact returns rfl trivial

end RustM4.Configured.SourceScheduledRewriting
