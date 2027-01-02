import Proofs.M4.SourceRenewingWalks

/-! A forwarded call: which parameters the owner supplies and which are missing. Every stored omission
and every stored problem is charged first. -/

namespace RustM4.Configured.SourceRenewing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledRewriting
open SourceReplaying (Brief Concise)
open SourceChoosing (Later)
open Patterns (Expansion Contents child Ready)

variable {K : graph.Node → Prop} {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map}
  {n : graph.Node} {Q : Nat → overlay.Origin → Prop} {x y i r c j z e P : Nat}
  {t : rewrite.Rewrites} {w : katlang_kernel.rewrite.Builder} {ps : graph.Patterns}
  {s : signature.Selection} {sc : scope.Scopes} {used : graph.Instance → Prop}
  {id : graph.Instance} {a : graph.Pattern} {d : signature.seal.Demand} {mt mt' : budget.Meter}

/-! ## The lists of a selection -/

/-- The lists that a rewrite reads from a selection have short walks. -/
structure Compact (h : graph.Graph) (s : signature.Selection) : Prop where
  external : ∀ ps, .Known (.External ps) ∈ s.system.signatures.val → Tight h ps
  answers : ∀ x, some x ∈ s.answers.val → Tight h x.patterns
  plans : ∀ x ∈ s.plans.val, Tight h x.parameters
  demands : ∀ x ∈ s.system.uses.val, ∀ d, x.demand = some d → Tight h d.patterns

private theorem tight_brief (finite : ∀ v ∈ h.patterns.val, ∃ ys, Expansion h v.val ys)
    (brief : Brief h 402653184 ps) (low : ps.val < h.patterns.val.length) : Tight h ps := by
  obtain ⟨ys,full⟩ := finite _ (List.getElem_mem low)
  have read := List.getElem?_eq_getElem low
  exact ⟨_,ys,read,full,brief _ ys read full⟩

theorem Compact.of (finite : ∀ v ∈ h.patterns.val, ∃ ys, Expansion h v.val ys)
    (choose : Elected h s) (short : Concise h s) : Compact h s where
  external := fun ps hit => tight_brief finite (short.external ps hit) (choose.external ps hit)
  answers := fun x hit => tight_brief finite (short.answers x hit) (choose.answers x hit)
  plans := fun x hit => tight_brief finite (short.plans x hit) (choose.plans x hit).2
  demands := fun x hit d eq => tight_brief finite (short.demands x hit d eq)
    (choose.demands x hit d eq).2.2

theorem contract_tight (choose : Elected h s) (few : Compact h s) (low : id.val < h.bodies.val.length) :
    signature.seal.Selection.contract s id ⦃ o => ∀ ps, o = some ps → Tight h ps ⦄ := by
  unfold signature.seal.Selection.contract
  obtain ⟨o,run,mem⟩ := finishes (signature_runs choose low)
  rw [run,bind_ok]
  cases o with
  | Family _ => exact returns rfl (by simp)
  | Absent => exact returns rfl (by simp)
  | Known l =>
    cases l with
    | External ps =>
      refine returns rfl ?_
      rintro _ ⟨⟩
      exact few.external _ mem
    | Equation k =>
      obtain ⟨o,run,known⟩ := finishes (answer_runs (s := s) k)
      dsimp only
      rw [run,bind_ok]
      cases o with
      | none => exact returns rfl (by simp)
      | some a =>
        refine returns rfl ?_
        rintro _ ⟨⟩
        exact few.answers a (known a rfl)

/-! ## The own names and shapes of a body -/

private theorem contract_loop (lists : Views h g) :
    ∀ (xs : List graph.Pattern) (it : core.slice.iter.Iter graph.Pattern)
      (l : scope.Index rewrite.Source) (q : catalog.Catalog) (z : Nat), Rest it xs →
      (∀ p ∈ xs, Snug h p) → Short l z → Few q z → z + xs.length < Usize.max →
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
      obtain ⟨key,run,_⟩ := finishes (describe_runs lists (kids a List.mem_cons_self))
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

theorem contract_runs (lists : Views h g) (q : Reached h sc used) (mine : used id)
    (low : id.val < h.bodies.val.length) :
    rewrite.forward.Contract.new g sc id ⦃ own => ∃ z, Shaped own z ⦄ := by
  have fit := RustM3.Driver.platform
  unfold rewrite.forward.Contract.new
  obtain ⟨l,run,one⟩ := finishes (Short.new rewrite.Source)
  obtain ⟨q1,run',two⟩ := finishes Few.new
  obtain ⟨v,read,here⟩ := q.level low
  obtain ⟨w,_,_,_,items,_,_,few,kids⟩ := lists.open (q.tight id mine v read)
  obtain ⟨it,iter,rest⟩ := finishes (into_runs w)
  rw [run,bind_ok,run',bind_ok,here,bind_ok,items,bind_ok,iter,bind_ok]
  obtain ⟨⟨l',q'⟩,run,z,a,b⟩ := finishes (contract_loop (id := id) lists _ it l q1 0 rest
    kids one two (by omega))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  exact returns rfl ⟨z,a,b⟩

theorem verdict_runs (note : Noted p t z) (q : Reaches h sc used) (lists : Views h g)
    (low : id.val < h.bodies.val.length) (snug : Snug h a)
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
    obtain ⟨key,run,_⟩ := finishes (describe_runs lists snug)
    obtain ⟨o,run',_⟩ := finishes (mine.shapes.find key)
    rw [run,bind_ok,run',bind_ok]
    dsimp only
    split
    · exact returns rfl trivial
    · obtain ⟨b,run,_⟩ := finishes (any_runs note q lists low snug)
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

/-! ## Entries that are charged -/

theorem Booked.omit (note : Booked K p t z) (v : alloc.vec.Vec rewrite.forward.Omission) :
    Booked K p {t with omissions := v} z :=
  ⟨note.lifted,note.ordinary,note.arranged,note.calls,note.applications,note.issues⟩

theorem Booked.issue (note : Booked K p t z) (room : spent t < Usize.max) {f : rewrite.forward.Fault}
    (ok : Faulted p f) (keep : ∀ i, reports.formation.fault_node f.problem = .ok i → K i) :
    ∃ v, alloc.vec.Vec.push t.issues f = .ok v ∧ Booked K p {t with issues := v} z ∧
      spent {t with issues := v} = spent t + 1 := by
  obtain ⟨v,push,eq⟩ := RustM2.push t.issues f (by unfold spent at room; omega)
  refine ⟨v,push,⟨note.lifted,note.ordinary,note.arranged,note.calls,note.applications,
    fun a hit => ?_⟩,by unfold spent; simp [eq]; omega⟩
  change a ∈ v.val at hit
  rw [eq,List.mem_append,List.mem_singleton] at hit
  rcases hit with hit | rfl
  · exact note.issues a hit
  · exact ⟨ok,keep⟩

theorem Booked.apply (note : Booked K p t z) (room : z < Usize.max) {f : rewrite.Application}
    (ok : Logged p f) : ∃ v, alloc.vec.Vec.push t.applications f = .ok v ∧
      Booked K p {t with applications := v} (z+1) ∧ spent {t with applications := v} = spent t := by
  have up := note.move (.refl p) (Nat.le_succ z)
  have size := note.applications.1
  obtain ⟨v,push,eq⟩ := RustM2.push t.applications f (by omega)
  refine ⟨v,push,⟨up.lifted,up.ordinary,up.arranged,up.calls,⟨by
    change v.val.length ≤ _
    simp [eq]; omega,fun a hit => ?_⟩,up.issues⟩,rfl⟩
  change a ∈ v.val at hit
  rw [eq,List.mem_append,List.mem_singleton] at hit
  rcases hit with hit | rfl
  · exact note.applications.2 a hit
  · exact ok

/-! ## The names of an ordinary parent -/

theorem next_index {α : Type} {items : Slice α} {i : Usize} (low : i.val < items.val.length) :
    (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
  have := items.property
  rw [Structural.saturated]
  simp only [Usize.max,Usize.numBits,UScalar.ofNatCore_val_eq] at *
  omega

private theorem plain_loop (items : Slice graph.Pattern) : ∀ (n : Nat) (m : budget.Meter)
    (plain : Bool) (i : Usize), i.val + n = items.val.length →
    rewrite.forward.Rewrites.ordinary_loop0 m items plain i ⦃ m' _b => Later m m' ⦄ := by
  intro n
  induction n with
  | zero =>
    intro m plain i at_
    rw [rewrite.forward.Rewrites.ordinary_loop0.eq_def]
    split
    · simp only [fetch,bind_ok]
      rw [List.getElem?_eq_none (by omega)]
      exact returns rfl (.refl m)
    · exact returns rfl (.refl m)
  | succ n ih =>
    intro m plain i at_
    rw [rewrite.forward.Rewrites.ordinary_loop0.eq_def]
    split
    · simp only [fetch,bind_ok]
      rw [List.getElem?_eq_getElem (by omega : i.val < items.val.length)]
      obtain ⟨⟨b,m1⟩,run,later⟩ := finishes (spends m 1#usize)
      dsimp only
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      refine via (fun r : budget.Meter × Bool => r.1 = m1) ?_ ?_
      · split
        · split
          · refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun c _ => ?_
            refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun c _ => ?_
            exact returns rfl rfl
          all_goals exact returns rfl rfl
        · exact returns rfl rfl
      rintro ⟨m2,p1⟩ rfl
      simp only [uncurry_apply_pair,lift,bind_ok]
      obtain ⟨⟨m3,b'⟩,run,after⟩ := finishes (ih m2 p1 (core.num.Usize.saturating_add i 1#usize)
        (by rw [next_index (items := items) (by omega)]; omega))
      exact returns run (later.trans after)
    · exact returns rfl (.refl m)

private theorem names_loop (q : Reaches h sc used) (low : id.val < h.bodies.val.length)
    (items : Slice graph.Pattern) {B : Nat} (most : B < Usize.max) :
    ∀ (n : Nat) (v : alloc.vec.Vec rewrite.forward.Omission) (m : budget.Meter) (i : Usize)
      (l : scope.Index Unit), i.val + n = items.val.length → v.val.length + left m ≤ B →
      Short l i.val → WP.spec (rewrite.forward.Rewrites.ordinary_loop1 v sc id m items i l)
        fun (v',a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,l') =>
          Later m ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ ∧
            v'.val.length + left ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ ≤ B ∧ Aligned l' := by
  intro n
  induction n with
  | zero =>
    intro v m i l at_ size few'
    rw [rewrite.forward.Rewrites.ordinary_loop1.eq_def]
    dsimp only
    split
    · simp only [fetch,bind_ok]
      rw [List.getElem?_eq_none (by omega)]
      exact returns rfl ⟨.refl m,size,few'.aligned⟩
    · exact returns rfl ⟨.refl m,size,few'.aligned⟩
  | succ n ih =>
    intro v m i l at_ size few'
    have bound := items.property
    rw [rewrite.forward.Rewrites.ordinary_loop1.eq_def]
    dsimp only
    split
    · simp only [fetch,bind_ok]
      rw [List.getElem?_eq_getElem (by omega : i.val < items.val.length)]
      dsimp only
      have next := next_index (items := items) (i := i) (by omega)
      refine via (fun r : alloc.vec.Vec rewrite.forward.Omission × budget.Meter × scope.Index Unit =>
        Later m r.2.1 ∧ r.1.val.length + left r.2.1 ≤ B ∧ Short r.2.2 (i.val+1)) ?_ ?_
      · have keep := returns (x := (v,m,l)) rfl (P := fun r : alloc.vec.Vec rewrite.forward.Omission ×
          budget.Meter × scope.Index Unit => Later m r.2.1 ∧ r.1.val.length + left r.2.1 ≤ B ∧
            Short r.2.2 (i.val+1)) ⟨.refl m,size,few'.more (Nat.le_succ _)⟩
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
            · obtain ⟨⟨b2,m1⟩,run,later,yes,no⟩ := finishes (charge m 4#usize)
              rw [run,bind_ok]
              simp only [uncurry_apply_pair]
              split
              · rename_i good
                have cost := (yes good).2
                have : (4#usize : Usize).val = 4 := rfl
                obtain ⟨⟨_,l1⟩,run,few1,_⟩ := finishes (few'.insert b1.name 0#usize () (by
                  simp only [Usize.max,Usize.numBits] at *
                  omega))
                obtain ⟨v1,push,eq⟩ := RustM2.push v
                  (⟨i,false,some b1.name⟩ : rewrite.forward.Omission) (by omega)
                rw [run,bind_ok]
                simp only [uncurry_apply_pair]
                rw [push]
                simp only [bind_ok,uncurry_apply_pair]
                exact returns rfl ⟨later,by dsimp only; simp [eq]; omega,few1⟩
              · simp only [bind_ok,uncurry_apply_pair]
                exact returns rfl ⟨later,by have := left_later later; dsimp only; omega,
                  few'.more (Nat.le_succ _)⟩
          · exact keep
        all_goals exact keep
      rintro ⟨v1,m1,l1⟩ ⟨later,size1,few1⟩
      simp only [uncurry_apply_pair,lift,bind_ok]
      obtain ⟨⟨v',a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,l'⟩,run,after,rest⟩ := finishes
        (ih v1 m1 (core.num.Usize.saturating_add i 1#usize) l1 (by rw [next]; omega) size1
          (by rw [next]; exact few1))
      exact returns run ⟨later.trans after,rest⟩
    · exact returns rfl ⟨.refl m,size,few'.aligned⟩

/-- An ordinary parent costs 6 for its entry, and 4 for each of its omissions. -/
theorem ordinary_runs (note : Booked K p t z) (q : Reaches h sc used) (lists : Views h g)
    (low : id.val < h.bodies.val.length) (inside : ps.val < h.patterns.val.length)
    (paid : Paid t mt P) (most : P ≤ 16777216) :
    rewrite.forward.Rewrites.ordinary t g sc id ps mt ⦃ t' m' => Booked K p t' z ∧ Later mt m' ∧
      Paid t' m' P ⦄ := by
  have fit := RustM3.Driver.platform
  unfold rewrite.forward.Rewrites.ordinary
  obtain ⟨w,_,_,run⟩ := lists.items inside
  rw [run,bind_ok]
  obtain ⟨⟨m1,plain⟩,run,one⟩ := finishes (plain_loop (alloc.vec.Vec.deref w) _ mt true 0#usize
    (by simp; rfl))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  split
  · obtain ⟨⟨b,m2⟩,run,two,yes,_⟩ := finishes (charge m1 6#usize)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · rename_i good
      have cost := (yes good).2
      have six : (6#usize : Usize).val = 6 := rfl
      have less := left_later one
      unfold Paid spent at paid
      obtain ⟨l,run,short⟩ := finishes (Short.new Unit)
      rw [run,bind_ok]
      obtain ⟨⟨v,i,i1,i2,i3,i4,i5,i6,i7,o,o1,l1⟩,run,three,size,aligned⟩ := finishes
        (names_loop q low (alloc.vec.Vec.deref w) (B := t.omissions.val.length + left m2) (by omega) _
          t.omissions m2 0#usize l (by simp; rfl) le_rfl (by simpa using short))
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      have base := note.omit v
      have all := (one.trans two).trans three
      split
      · exact returns rfl ⟨base,all,by unfold Paid spent; dsimp only; omega⟩
      · obtain ⟨⟨_,l2⟩,run,few2,known⟩ := finishes ((Short.mk note.ordinary.1 le_rfl).insert id ps
          (⟨alloc.vec.Vec.len t.omissions,alloc.vec.Vec.len v,l1⟩ : rewrite.forward.Ordinary) (by omega))
        rw [run,bind_ok]
        simp only [uncurry_apply_pair]
        have size2 := few2.size
        refine returns rfl ⟨⟨base.lifted,⟨few2.aligned,fun a hit => ?_⟩,base.arranged,
          base.calls,base.applications,base.issues⟩,all,by unfold Paid spent; dsimp only; omega⟩
        rcases known a hit with old | rfl
        · exact note.ordinary.2 a old
        · exact aligned
    · exact returns rfl ⟨note,one.trans two,paid.later (one.trans two) rfl⟩
  · exact returns rfl ⟨note,one,paid.later one rfl⟩

theorem remaining_runs (items : Slice graph.Pattern) {i i1 : Usize} {names : scope.Index Unit}
    (aligned : Aligned names) : ∀ (n : Nat) (m : budget.Meter) (seen : scope.Index Unit)
      (count j : Usize), j.val + n = items.val.length → Short seen j.val →
      rewrite.forward.Ordinary.remaining_loop i i1 names items m seen count j ⦃ _o m' =>
        Later m m' ⦄ := by
  intro n
  induction n with
  | zero =>
    intro m seen count j at_ _
    rw [rewrite.forward.Ordinary.remaining_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    exact returns rfl (.refl m)
  | succ n ih =>
    intro m seen count j at_ short
    have bound := items.property
    rw [rewrite.forward.Ordinary.remaining_loop.eq_def]
    dsimp only
    split
    · split
      · obtain ⟨⟨b1,m1⟩,run,later⟩ := finishes (spends m 1#usize)
        rw [run,bind_ok]
        simp only [uncurry_apply_pair]
        have next := next_index (items := items) (i := j) (by omega)
        refine via (fun r : budget.Meter × scope.Index Unit × Usize => r.1 = m1 ∧
          Short r.2.1 (j.val+1)) ?_ ?_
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
                · obtain ⟨⟨f,l⟩,run,few1,_⟩ := finishes (short.insert b2.name 0#usize () (by
                    simp only [Usize.max,Usize.numBits] at *
                    omega))
                  exact returns run few1
                · exact returns rfl keep
              all_goals exact returns rfl keep
            rintro ⟨b2,l⟩ few1
            simp only [uncurry_apply_pair]
            refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun c _ => ?_
            exact returns rfl ⟨rfl,few1⟩
          · exact returns rfl ⟨rfl,short.more (Nat.le_succ _)⟩
        rintro ⟨m2,l,count1⟩ ⟨rfl,few1⟩
        simp only [uncurry_apply_pair,lift,bind_ok]
        obtain ⟨⟨o,m3⟩,run,after⟩ := finishes (ih m2 l count1
          (core.num.Usize.saturating_add j 1#usize) (by rw [next]; omega) (by rw [next]; exact few1))
        exact returns run (later.trans after)
      · exact returns rfl (.refl m)
    · exact returns rfl (.refl m)

theorem flat_runs (items : Slice graph.Pattern) : ∀ (n : Nat) (flat : Bool) (i : Usize),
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
      rw [next_index (items := items) (by omega)]
      omega
    · exact returns rfl trivial

end RustM4.Configured.SourceRenewing
