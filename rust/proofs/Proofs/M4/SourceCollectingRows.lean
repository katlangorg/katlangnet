import Proofs.M4.SourceCollectingClause

/-! The text of one body. Every expression but the receiver and the fallback
of a dot is paid before it waits, and so is the step that takes it from the
stack. So the clock bounds the stack, whatever an expression writes. -/

namespace RustM4.Configured.SourceCollecting.Reader

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored Later
open SourceScheduledReadings (Stored Signed Later Pile later_tick insert_any known_runs
  directive_runs holding_runs holders_runs pile_new)
open exposure.clause (Piece Part)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {c d : exposure.clause.Clause} {P e r k m z : Nat} {i j : Usize} {id : graph.Instance}
  {n : graph.Node} {w : walk.Pending graph.Node}

/-- The stack of a walk. Each unit that is left is good for two more
expressions, and `z` more may wait unpaid. -/
private def Waiting (g : graph.Graph) (c : exposure.clause.Clause) (z : Nat)
    (w : walk.Pending graph.Node) : Prop :=
  ∃ l, Pile (Stored g) Usize.max l w ∧ l + 2 * left c.paths.clock + z ≤ Usize.max

private theorem Waiting.weaken {y : Nat} (h : Waiting g c z w) (le : y ≤ z) : Waiting g c y w := by
  obtain ⟨l,pile,room⟩ := h
  exact ⟨l,pile,by omega⟩

private theorem Waiting.after (h : Waiting g c z w) (le : left d.paths.clock ≤ left c.paths.clock) :
    Waiting g d z w := by
  obtain ⟨l,pile,room⟩ := h
  exact ⟨l,pile,by omega⟩

private theorem Waiting.paid (h : Waiting g c z w) {u : Nat}
    (le : left d.paths.clock + u ≤ left c.paths.clock) : Waiting g d (z+2*u) w := by
  obtain ⟨l,pile,room⟩ := h
  exact ⟨l,pile,by omega⟩

private theorem Waiting.push_runs (h : Waiting g c (z+1) w) (low : Stored g n) :
    walk.Pending.push w n ⦃ y => Waiting g c z y ⦄ := by
  obtain ⟨l,pile,room⟩ := h
  obtain ⟨y,run,next⟩ := finishes (pile.push_runs low (by omega) le_rfl)
  exact returns run ⟨l+1,next,by omega⟩

/-- Every copy of the child loop pays for a child and pushes it. -/
private theorem child_steps {t : graph.Term} {xs : List Address}
    (ordered : children g t = some xs) (all : ∀ x ∈ xs, Stored g x.1)
    {L : Usize → exposure.clause.Clause → walk.Pending graph.Node →
      Result (exposure.clause.Clause × walk.Pending graph.Node)}
    (step : ∀ i c w, L i c w = (do
      let o ← walk.child g t i
      match o with
      | none => ok (c,w)
      | some x =>
        let (node,_) := x
        let (b,m) ← budget.Meter.spend c.paths.clock 1#usize
        if b then
          let w1 ← walk.Pending.push w node
          let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
          L i1 {c with paths := {c.paths with clock := m}} w1
        else ok ({c with paths := {c.paths with clock := m}},w))) : ∀ (N : Nat) (i : Usize)
      {c : exposure.clause.Clause} {w : walk.Pending graph.Node}, left c.paths.clock < N →
        Bright g P e r k c → Waiting g c z w → L i c w ⦃ d y =>
          Bright g P e r k d ∧ Later c d ∧ Waiting g d z y ⦄ := by
  intro N
  induction N with
  | zero => intro i c w bad; omega
  | succ N ih =>
    intro i c w fuel fine wait
    rw [step]
    obtain ⟨o,run,at_⟩ := child_order ordered i
    rw [run,bind_ok]
    cases o with
    | none => exact returns rfl ⟨fine,.refl c,wait⟩
    | some x =>
      obtain ⟨node,place⟩ := x
      have same : (address (node,place)).1 = node := by unfold address; cases place <;> rfl
      have low : Stored g node := by
        have one := all _ (List.mem_of_getElem? at_.symm)
        rwa [same] at one
      dsimp only
      simp only [uncurry_apply_pair]
      go spend_runs c.paths.clock as ⟨b,m⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      have next := fine.clock le
      have on := later_tick (c := c) le
      split
      case isFalse => exact returns rfl ⟨next,on,wait.after le⟩
      next paid =>
      have less := less paid
      go ((wait.paid (d := {c with paths := {c.paths with clock := m}}) (u := 1)
        (by dsimp only; omega)).weaken (y := z+1) (by omega)).push_runs low as y more
      simp only [lift,bind_ok]
      obtain ⟨⟨d,q⟩,last,one,two,three⟩ := finishes (ih (core.num.Usize.saturating_add i 1#usize)
        (by dsimp only; omega) next more)
      exact returns last ⟨one,on.trans two,three⟩

private theorem slots_loop : ∀ (xs : List graph.Node) it (w : walk.Pending graph.Node), Rest it xs →
    (∀ x ∈ xs, Stored g x) → Waiting g c (z + xs.length) w →
      exposure.clause.Clause.slots_loop it w ⦃ y => Waiting g c z y ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it w rest _ wait
    rw [exposure.clause.Clause.slots_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl wait
  | cons x xs ih =>
    intro it w rest all wait
    obtain ⟨jt,get,later⟩ := more rest
    rw [exposure.clause.Clause.slots_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go Waiting.push_runs (z := z + xs.length) wait (all x List.mem_cons_self) as y next
    exact ih jt y later (fun y hit => all y (List.mem_cons_of_mem _ hit)) next

private theorem slots_runs (h : Mapped p g s f map) (ok : Bright g P e r k c)
    (wait : Waiting g c z w) {q : graph.Rows} (low : q.val < g.rows.val.length) :
    katlang_kernel.exposure.clause.Clause.slots c g q w ⦃ d y =>
      Bright g P e r k d ∧ Later c d ∧ Waiting g d z y ⦄ := by
  unfold katlang_kernel.exposure.clause.Clause.slots
  go bundle_runs low as ys ⟨zs,row,list⟩
  dsimp only
  go spent_runs c.paths.clock (Slice.len ys) as ⟨b,m⟩ ⟨later,_,less⟩
  simp only [uncurry_apply_pair]
  have le := later.left
  have next := ok.clock le
  have on := later_tick (c := c) le
  split
  case isFalse => exact returns rfl ⟨next,on,wait.after le⟩
  next paid =>
  have less := less paid
  have size : (Slice.len ys).val = zs.val.length := by rw [← list]; simp
  go slice_runs ys as it rest
  rw [list] at rest
  go slots_loop (z := z) (c := {c with paths := {c.paths with clock := m}}) zs.val it w rest
    (h.rows zs (List.mem_of_getElem? row)) ((wait.paid (u := zs.val.length)
      (by dsimp only; omega)).weaken (by omega)) as y more
  exact returns rfl ⟨next,on,more⟩

/-- One expression leaves at most two others unpaid. -/
private theorem expression_runs (h : Mapped p g s f map) (sign : Signed p f)
    (ok : Bright g P e r (k+2) c) {t : exposure.clause.Text}
    (low : t.site.val < p.bodies.val.length) (inside : Stored g n) (wait : Waiting g c (z+2) w) :
    katlang_kernel.exposure.clause.Clause.expression c g ⟨s,f,map⟩ t n w ⦃ d y =>
      Bright g P e r k d ∧ Later c d ∧ Waiting g d z y ⦄ := by
  have idle : Bright g P e r k c := ok.weaken le_rfl le_rfl (by omega)
  have same : Waiting g c z w := wait.weaken (by omega)
  unfold katlang_kernel.exposure.clause.Clause.expression
  go stored_runs inside as b read
  obtain ⟨xs,ordered,_,all⟩ := h.children_listed (listed g) (h.terms b (List.mem_of_getElem? read))
  have plain : ∀ {L : Usize → exposure.clause.Clause → walk.Pending graph.Node →
      Result (exposure.clause.Clause × walk.Pending graph.Node)},
      (∀ i c w, L i c w = (do
        let o ← walk.child g b.term i
        match o with
        | none => .ok (c,w)
        | some x =>
          let (node,_) := x
          let (b,m) ← budget.Meter.spend c.paths.clock 1#usize
          if b then
            let w1 ← walk.Pending.push w node
            let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
            L i1 {c with paths := {c.paths with clock := m}} w1
          else .ok ({c with paths := {c.paths with clock := m}},w))) → (do
        let q ← graph.Graph.property g f.prelude.directive
        let o ← modules.directive g q.name n
        if core.option.Option.is_some o then do
          let c1 ← exposure.clause.Clause.change c t.reader.value
          .ok (c1,w)
        else L 0#usize c w) ⦃ d y => Bright g P e r k d ∧ Later c d ∧ Waiting g d z y ⦄ := by
    intro L step
    go h.property h.directive as q _
    go directive_runs h.toView inside q.name as o _
    split
    · go changed_runs idle t.reader.value as d ⟨one,on⟩
      exact returns rfl ⟨one,on,same.after on.left⟩
    · exact child_steps ordered all step _ 0#usize (Nat.lt_succ_self _) idle same
  cases eq : b.term <;> rw [eq] at plain
  case Read x =>
    dsimp only
    go reading_runs h sign ok low inside false as d ⟨one,on⟩
    exact returns rfl ⟨one,on,same.after on.left⟩
  case Parameter x =>
    dsimp only
    go parameter_runs h.toView (ok.weaken (k' := k+1) le_rfl le_rfl (by omega)) low x t.reader
      as d ⟨one,on⟩
    exact returns rfl ⟨one,on,same.after on.left⟩
  case Block x => exact returns rfl ⟨idle,.refl c,same⟩
  case Dot x y q o v =>
    obtain ⟨one,two,three⟩ := h.dot_low read eq
    dsimp only
    go stored_runs one as b1 _
    refine via (fun _ => True) (by quick) fun b2 _ => ?_
    refine via (fun x : exposure.clause.Clause × walk.Pending graph.Node =>
      Bright g P e r k x.1 ∧ Later c x.1 ∧ Waiting g x.1 (z+1) x.2) ?_ ?_
    · split
      · go reading_runs h sign ok low one true as d ⟨fine,on⟩
        exact returns rfl ⟨fine,on,(wait.weaken (by omega)).after on.left⟩
      · go wait.push_runs one as v next
        exact returns rfl ⟨idle,.refl c,next⟩
    rintro ⟨d,v⟩ ⟨fine,on,wait⟩
    simp only [uncurry_apply_pair]
    go h.at_runs inside as q1 _
    refine via (fun _ => True) (by unfold exposure.collect.reads_fallback; quick) fun b3 _ => ?_
    refine via (fun v : walk.Pending graph.Node => Waiting g d z v) ?_ fun v wait => ?_
    · split
      · exact wait.push_runs two
      · exact returns rfl (wait.weaken (by omega))
    cases o with
    | none => exact returns rfl ⟨fine,on,wait⟩
    | some q2 =>
      obtain ⟨⟨d2,y⟩,run,fine,on',wait⟩ := finishes (slots_runs h fine wait (three q2 rfl))
      exact returns run ⟨fine,on.trans on',wait⟩
  case Number a =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop0 i c g w a)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop0.eq_def ..
  case Text a b =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop1 i c g w a b)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop1.eq_def ..
  case Boolean a =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop2 i c g w a)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop2.eq_def ..
  case Empty =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop3 i c g w)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop3.eq_def ..
  case Hole =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop4 i c g w)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop4.eq_def ..
  case Grace a b x =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop5 i c g w a b x)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop5.eq_def ..
  case Capture a =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop6 i c g w a)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop6.eq_def ..
  case List a =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop7 i c g w a)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop7.eq_def ..
  case Call a b =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop8 i c g w a b)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop8.eq_def ..
  case Select a b =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop9 i c g w a b)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop9.eq_def ..
  case Spread a b =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop10 i c g w a b)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop10.eq_def ..
  case Unary a b =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop11 i c g w a b)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop11.eq_def ..
  case Binary a b x =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop12 i c g w a b x)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop12.eq_def ..
  case Comparison a b =>
    dsimp only
    exact plain (L := fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop13 i c g w a b)
      fun i c w => katlang_kernel.exposure.clause.Clause.expression_loop13.eq_def ..

private theorem rows_loop (h : Mapped p g s f map) (sign : Signed p f) {t : exposure.clause.Text}
    (low : t.site.val < p.bodies.val.length) : ∀ N (w : walk.Pending graph.Node)
      (c : exposure.clause.Clause), left c.paths.clock < N → Bright g P e r k c →
        Waiting g c 0 w →
          katlang_kernel.exposure.clause.Clause.rows_loop w c g s f map t ⦃ d => Bright g P e r k d ⦄ := by
  intro N
  induction N with
  | zero => intro w c bad; omega
  | succ N ih =>
    intro w c fuel ok ⟨l,pile,room⟩
    rw [katlang_kernel.exposure.clause.Clause.rows_loop.eq_def]
    go pile.pop_runs as ⟨o,w1⟩ ⟨_,each⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl ok
    | some n =>
      obtain ⟨inside,l,same,rest⟩ := each n rfl
      dsimp only
      go spend_runs c.paths.clock as ⟨b,m1⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      split
      case isFalse => exact returns rfl (ok.clock le)
      next paid =>
      have less := less paid
      obtain ⟨aligned,size⟩ := SourceScheduledReadings.Clear.seen ok
      go insert_any aligned t.container n () (by omega) as ⟨b1,u⟩ ⟨fine,old,new⟩
      simp only [uncurry_apply_pair]
      cases b1 with
      | false =>
        cases old rfl
        simp only [Bool.false_eq_true,↓reduceIte]
        exact ih w1 _ (by dsimp only; omega) (ok.clock le) ⟨l,rest,by dsimp only; omega⟩
      | true =>
        obtain ⟨_,entries,_⟩ := new rfl
        simp only [↓reduceIte]
        have tall : u.entries.val.length = c.seen.entries.val.length + 1 := by
          rw [entries]
          simp
        have rich : Bright g P e r (k+2)
            {c with seen := u, paths := {c.paths with clock := m1}} :=
          SourceScheduledReadings.Clear.see
            ((ok.paid (m := m1) (u := 1) (by omega)).weaken (by omega) (by omega)
              (show k+2 ≤ k+3*1 by omega)) fine (by dsimp only; omega)
        go expression_runs (z := 0) h sign rich (t := t) low inside
          ⟨l,rest,by dsimp only; omega⟩ as ⟨d,w2⟩ ⟨fine1,on,more⟩
        simp only [uncurry_apply_pair]
        have fewer := on.left
        dsimp only at fewer
        exact ih w2 d (by omega) fine1 more

private theorem rows_runs (h : Mapped p g s f map) (sign : Signed p f) (ok : Bright g P e r k c)
    {t : exposure.clause.Text} (low : t.site.val < p.bodies.val.length) (inside : Stored g n) :
    katlang_kernel.exposure.clause.Clause.rows c g ⟨s,f,map⟩ t n ⦃ d => Bright g P e r k d ⦄ := by
  have room := SourceScheduledReadings.Clear.fresh ok
  have top : 1 ≤ Usize.max := by scalar_tac
  unfold katlang_kernel.exposure.clause.Clause.rows
  go pile_new (Stored g) Usize.max as w none
  go none.push_runs inside (by omega) le_rfl as w one
  exact rows_loop h sign low _ w c (Nat.lt_succ_self _) ok ⟨0+1,one,by omega⟩

/-- Every copy of the output loop walks the rows in order. -/
private theorem written_steps (h : Mapped p g s f map) (sign : Signed p f)
    {t : exposure.clause.Text} (low : t.site.val < p.bodies.val.length)
    {L : core.slice.iter.Iter graph.Node → exposure.clause.Clause → Result exposure.clause.Clause}
    (step : ∀ it c, L it c = (do
      let (o,jt) ← core.slice.iter.IteratorSliceIter.next it
      match o with
      | none => .ok c
      | some n =>
        let d ← katlang_kernel.exposure.clause.Clause.rows c g ⟨s,f,map⟩ t n
        L jt d)) :
    ∀ (xs : List graph.Node) it c, Rest it xs → (∀ x ∈ xs, Stored g x) → Bright g P e r k c →
      L it c ⦃ d => Bright g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [step,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    rw [step,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go rows_runs h sign ok (t := t) low (all x List.mem_cons_self) as d next
    exact ih jt d later (fun y hit => all y (List.mem_cons_of_mem _ hit)) next

private theorem written_runs (h : Mapped p g s f map) (sign : Signed p f)
    (ok : Bright g P e r k c) {t : exposure.clause.Text}
    (low : t.site.val < p.bodies.val.length) (inner : t.container.val < p.bodies.val.length) :
    katlang_kernel.exposure.clause.Clause.written c g ⟨s,f,map⟩ t ⦃ d => Bright g P e r k d ⦄ := by
  unfold katlang_kernel.exposure.clause.Clause.written
  go h.body inner as b ⟨read,fields⟩
  go h.property h.directive as q _
  go holding_runs h.toView inner q.name as b1 _
  split
  · obtain ⟨d,run,fine,_⟩ := finishes (changed_runs ok t.reader.value)
    exact returns run fine
  obtain ⟨_,out,_,_,target,_⟩ := fields
  have each : ∀ {L : core.slice.iter.Iter graph.Node → exposure.clause.Clause →
      Result exposure.clause.Clause}, (∀ it c, L it c = (do
      let (o,jt) ← core.slice.iter.IteratorSliceIter.next it
      match o with
      | none => .ok c
      | some n =>
        let d ← katlang_kernel.exposure.clause.Clause.rows c g ⟨s,f,map⟩ t n
        L jt d)) → (do
      let ys ← graph.Graph.bundle_items g b.output
      let it ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter ys
      L it c) ⦃ d => Bright g P e r k d ⦄ := by
    intro L step
    go bundle_runs out as ys ⟨zs,row,list⟩
    go slice_runs ys as it rest
    rw [list] at rest
    exact written_steps h sign low step zs.val it c rest
      (h.rows zs (List.mem_of_getElem? row)) ok
  cases eq : b.kind <;> rw [eq] at target
  case Alias x y z =>
    dsimp only
    exact rows_runs h sign ok low target
  case Inferred =>
    exact each fun it c => katlang_kernel.exposure.clause.Clause.written_loop0.eq_def ..
  case Written =>
    exact each fun it c => katlang_kernel.exposure.clause.Clause.written_loop1.eq_def ..
  case Branch =>
    exact each fun it c => katlang_kernel.exposure.clause.Clause.written_loop2.eq_def ..
  case Family =>
    exact each fun it c => katlang_kernel.exposure.clause.Clause.written_loop3.eq_def ..
  case Native =>
    exact each fun it c => katlang_kernel.exposure.clause.Clause.written_loop4.eq_def ..

private theorem body_loop (h : Mapped p g s f map) (sign : Signed p f)
    (low : id.val < p.bodies.val.length) (b : Bool) :
    ∀ (xs : List graph.Instance) it c, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      Bright g P e r k c → katlang_kernel.exposure.clause.Clause.body_loop it c g s f map id b
        ⦃ d => Bright g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [katlang_kernel.exposure.clause.Clause.body_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    rw [katlang_kernel.exposure.clause.Clause.body_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go known_runs ok x as o _
    cases o with
    | none => exact ih jt c later all' ok
    | some q =>
      dsimp only
      go written_runs h sign ok (t := ⟨id,x,q,b⟩) low (all x List.mem_cons_self) as d next
      exact ih jt d later all' next

/-- The text of one body and the texts of its holders. -/
theorem body_runs (h : Mapped p g s f map) (sign : Signed p f) (ok : Bright g P e r k c)
    (low : id.val < p.bodies.val.length) (b : Bool) :
    katlang_kernel.exposure.clause.Clause.body c g ⟨s,f,map⟩ id b ⦃ d => Bright g P e r k d ⦄ := by
  unfold katlang_kernel.exposure.clause.Clause.body
  go known_runs ok id as o _
  refine via (Bright g P e r k) ?_ fun d ok => ?_
  · cases o with
    | none => exact returns rfl ok
    | some q => exact written_runs h sign ok (t := ⟨id,id,q,b⟩) low low
  · go holders_runs h.toView low as v ⟨_,all⟩
    dsimp only
    go iter_runs v as it rest
    exact body_loop h sign low b v.val it d rest all ok

end RustM4.Configured.SourceCollecting.Reader
