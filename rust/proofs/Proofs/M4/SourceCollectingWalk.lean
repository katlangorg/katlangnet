import Proofs.M4.SourceCollectingPaths
import Proofs.M4.SourceScheduledChecksChildren

/-! The expression walk of the metered collection. A paid task leaves at
most two operands without a payment of their own, and every other operand
pays before it waits. So three places for each unit of work hold the
stack. -/

namespace RustM4.Configured.SourceCollecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {N j d z : Nat} {Q : graph.Node → Prop}

/-- The waiting tasks, the rest of the clock and `z` more tasks fit. -/
def Wide (Q : graph.Node → Prop) (F : Access.Flow) (z : Nat)
    (w : walk.Pending (graph.Node × exposure.Slot)) : Prop :=
  ∃ m, SourceScheduledSettlement.Stack (Queued Q F) m w ∧ m + 3 * left F.clock + z ≤ Usize.max

/-- Room that is not used may be given back. -/
theorem Wide.weaken {w : walk.Pending (graph.Node × exposure.Slot)} {y : Nat} (h : Wide Q F z w)
    (le : y ≤ z) : Wide Q F y w := by
  obtain ⟨m,stack,fits⟩ := h
  exact ⟨m,stack,by omega⟩

/-- A call on the flow leaves the waiting tasks their room. -/
theorem Wide.after {w : walk.Pending (graph.Node × exposure.Slot)} (h : Wide Q F z w)
    (a : After g s paths N F j d T) : Wide Q T z w := by
  obtain ⟨m,stack,fits⟩ := h
  have := a.spent
  exact ⟨m,carried stack a.size,by omega⟩

/-- `a` paid units leave room for `3*a` tasks. -/
private theorem Wide.paid {w : walk.Pending (graph.Node × exposure.Slot)} (h : Wide Q F z w)
    (a : After g s paths N F j d T) {n : Nat} (less : left T.clock + n ≤ left F.clock) :
    Wide Q T (z + 3 * n) w := by
  obtain ⟨m,stack,fits⟩ := h
  exact ⟨m,carried stack a.size,by omega⟩

/-- One more task waits. -/
theorem Wide.push_runs {w : walk.Pending (graph.Node × exposure.Slot)} (h : Wide Q F (z+1) w)
    {x : graph.Node} (ok : Q x) {r : exposure.Slot} (inside : r.val < F.sets.val.length) :
    walk.Pending.push w (x,r) ⦃ y => Wide Q F z y ⦄ := by
  obtain ⟨m,stack,fits⟩ := h
  obtain ⟨y,run,next⟩ := finishes (SourceScheduledSettlement.push_runs stack (by omega) (y := (x,r))
    ⟨ok,inside⟩)
  exact returns run ⟨m+1,next,by omega⟩

private theorem items_pushed {r : exposure.Slot} (inside : r.val < F.sets.val.length)
    (xs : List graph.Node) : ∀ {it : core.slice.iter.Iter graph.Node}
      {w : walk.Pending (graph.Node × exposure.Slot)}, Rest it xs → (∀ x ∈ xs, Q x) →
      Wide Q F (z + xs.length) w →
        exposure.collect.Flow.bundle_loop it w r ⦃ y => Wide Q F z y ⦄ := by
  induction xs with
  | nil =>
    intro it w tail _ wide
    rw [exposure.collect.Flow.bundle_loop.eq_def,exhausted tail,bind_ok]
    exact returns rfl wide
  | cons x xs ih =>
    intro it w tail all wide
    obtain ⟨jt,get,rest⟩ := more tail
    rw [exposure.collect.Flow.bundle_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    go wide.push_runs (z := z + xs.length) (all x List.mem_cons_self) inside as y next
    exact ih rest (fun y hit => all y (List.mem_cons_of_mem x hit)) next

/-- A new bundle pays for its items and gets a slot. Later readers of its
site join this slot. -/
theorem bundle_runs (h : Mapped p g s f map) (v : Grows g s paths N F (j+1) d)
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {r : exposure.Slot}
    (inside : r.val < F.sets.val.length) {n : graph.Rows} {xs : alloc.vec.Vec graph.Node}
    (read : g.rows.val[n.val]? = some xs) (items : ∀ x ∈ xs.val, Q x)
    {w : walk.Pending (graph.Node × exposure.Slot)} (wide : Wide Q F z w) :
    katlang_kernel.exposure.collect.Flow.bundle F g i r n w ⦃ t y => After g s paths N F j d t ∧
      Wide Q t z y ⦄ := by
  have take : graph.Graph.bundle_items g n = .ok (alloc.vec.Vec.deref xs) := by
    simp [graph.Graph.bundle_items,fetch,deref_val,read]
  have stay := v.still.weaken (Nat.le_succ j) le_rfl
  unfold katlang_kernel.exposure.collect.Flow.bundle
  simp only [take,bind_ok,core.slice.Slice.is_empty]
  split
  · exact returns rfl ⟨stay,wide⟩
  next some_ =>
  go index_runs v.shared i n as o hit
  cases o with
  | some known =>
    dsimp only
    go v.join_runs known r as ⟨b,u⟩ good
    simp only [uncurry_apply_pair]
    split
    · go good.flow.edge_runs (i := known) (r := r) (v.known _ _ _ (hit known rfl)) inside as t next
      have all := good.then next
      exact returns rfl ⟨all,wide.after all⟩
    · exact returns rfl ⟨good,wide.after good⟩
  | none =>
    dsimp only
    obtain ⟨⟨b,u⟩,run,plain,paid⟩ := finishes (v.spend_runs (Slice.len (alloc.vec.Vec.deref xs)))
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    cases b with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact returns rfl ⟨plain.weaken (Nat.le_succ j) le_rfl,wide.after plain⟩
    | true =>
    have size : (Slice.len (alloc.vec.Vec.deref xs)).val = xs.val.length := by simp
    have positive : 0 < xs.val.length := by
      rcases Nat.eq_zero_or_pos xs.val.length with zero | more
      · exact (some_ (by simp [zero])).elim
      · exact more
    simp only [↓reduceIte]
    obtain ⟨less,next⟩ := paid rfl
    rw [size] at less next
    have ready := next.weaken (i := j+2) (by omega) (le_max_left d 4096)
    go ready.flow.slot_runs (o := .At i) (by
      change i.val < F.levels.links.val.length
      rw [v.links,h.wide,h.count]
      exact site) as ⟨x,t⟩ ⟨one,here⟩
    simp only [uncurry_apply_pair]
    go one.flow.bundled_runs i n (x := x) here as ⟨b,c⟩ two
    simp only [uncurry_apply_pair]
    have both := (next.then one).then two
    go two.flow.edge_runs (i := x) (r := r) here (inside.trans_le both.size) as y three
    have all := both.then three
    have fewer := all.spent
    have steps := one.spent
    have steps' := three.spent
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    go items_pushed (F := y) (r := x) (here.trans_le three.size) xs.val
      (it := ⟨alloc.vec.Vec.deref xs,0⟩) (by simp [Rest]) items
      ((wide.paid all (n := xs.val.length) (by dsimp only at steps steps'; omega)).weaken
        (y := z + xs.val.length) (by omega)) as q last
    exact returns rfl ⟨all,last⟩

/-- Every copy of the operand loop pays for an operand before it waits. -/
private theorem descend_steps {e : graph.Term} {xs : List Address}
    (ordered : children g e = some xs) {r : exposure.Slot}
    {L : Usize → Access.Flow → walk.Pending (graph.Node × exposure.Slot) →
      Result (Access.Flow × walk.Pending (graph.Node × exposure.Slot))}
    (step : ∀ i F w, L i F w = (do
      let o ← walk.child g e i
      match o with
      | none => ok (F,w)
      | some x =>
        let (node,_) := x
        let (b,m) ← budget.Meter.spend F.clock 1#usize
        if b then
          let w1 ← walk.Pending.push w (node,r)
          let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
          L i1 {F with clock := m} w1
        else ok ({F with clock := m},w))) (all : ∀ x ∈ xs, Q x.1) (l : Nat) :
    ∀ (i : Usize) {F : Access.Flow} {w : walk.Pending (graph.Node × exposure.Slot)},
      Grows g s paths N F j d → left F.clock < l → r.val < F.sets.val.length → Wide Q F z w →
        L i F w ⦃ t y => After g s paths N F j d t ∧ Wide Q t z y ⦄ := by
  induction l with
  | zero => exact fun _ _ _ _ bound => absurd bound (Nat.not_lt_zero _)
  | succ l ih =>
    intro i F w v bound inside wide
    rw [step]
    obtain ⟨o,run,at_⟩ := child_order ordered i
    rw [run,bind_ok]
    cases o with
    | none => exact returns rfl ⟨v.still,wide⟩
    | some x =>
      obtain ⟨node,place⟩ := x
      have same : (address (node,place)).1 = node := by unfold address; cases place <;> rfl
      have ok' : Q node := by
        have one := all _ (List.mem_of_getElem? at_.symm)
        rwa [same] at one
      dsimp only
      simp only [uncurry_apply_pair]
      obtain ⟨⟨b,u⟩,run,plain,paid⟩ := finishes (v.spend_runs 1#usize)
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      cases b with
      | false => exact returns rfl ⟨plain,wide.after plain⟩
      | true =>
        obtain ⟨less,_⟩ := paid rfl
        have one : (1#usize : Usize).val = 1 := rfl
        rw [one] at less
        simp only [↓reduceIte]
        go ((wide.paid plain less).weaken (y := z+1) (by omega)).push_runs ok' inside as y next
        simp only [lift,bind_ok]
        obtain ⟨⟨t,q⟩,last,good,fine⟩ := finishes (ih (core.num.Usize.saturating_add i 1#usize)
          plain.flow (by dsimp only; omega) inside next)
        exact returns last ⟨plain.then good,fine⟩

/-- One step into a term leaves at most one operand unpaid. -/
theorem descend_runs (h : Mapped p g s f map) (v : Grows g s paths N F (j+1) d)
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {r : exposure.Slot}
    (inside : r.val < F.sets.val.length) {e : graph.Term}
    (low : Host.Storage.TermAddress g g.bodies.val.length e)
    (own : ∀ xs, children g e = some xs → ∀ x ∈ xs, Q x.1)
    {w : walk.Pending (graph.Node × exposure.Slot)} (wide : Wide Q F (z+1) w) :
    katlang_kernel.exposure.collect.Flow.descend F g i r e w ⦃ t y => After g s paths N F j d t ∧
      Wide Q t z y ⦄ := by
  obtain ⟨xs,ordered,_⟩ := h.children_listed (listed g) low
  have steps := fun (L : Usize → Access.Flow → walk.Pending (graph.Node × exposure.Slot) →
      Result (Access.Flow × walk.Pending (graph.Node × exposure.Slot))) step =>
    descend_steps ordered (L := L) step (own xs ordered) _ 0#usize
      (v.weaken (Nat.le_succ j) le_rfl) (Nat.lt_succ_self _) inside (wide.weaken (Nat.le_succ z))
  have bundled {r' : graph.Rows} (at_ : r'.val < g.rows.val.length) (eq : rowed e = some r')
      {w : walk.Pending (graph.Node × exposure.Slot)} (wide : Wide Q F z w) :
      katlang_kernel.exposure.collect.Flow.bundle F g i r r' w ⦃ t y => After g s paths N F j d t ∧
        Wide Q t z y ⦄ := by
    obtain ⟨ys,read,_⟩ := h.toView.row_read (listed g) at_
    exact bundle_runs h v site inside read (row_own eq read own) wide
  unfold katlang_kernel.exposure.collect.Flow.descend
  cases e
  case Block id =>
    have at_ : id.val < F.sets.val.length := by
      cases low with
      | ordinary t => exact (show id.val < g.bodies.val.length from t).trans_le v.slots
    dsimp only
    go v.edge_runs (i := id) (r := r) at_ inside as t good
    have all := good.weaken (Nat.le_succ j) le_rfl
    exact returns rfl ⟨all,(wide.after all).weaken (Nat.le_succ z)⟩
  case Capture r' =>
    exact bundled (by cases low with | ordinary t => exact t) rfl (wide.weaken (Nat.le_succ z))
  case List r' =>
    exact bundled (by cases low with | ordinary t => exact t) rfl (wide.weaken (Nat.le_succ z))
  case Call x r' =>
    have at_ : r'.val < g.rows.val.length := by cases low with | ordinary t => exact t.2
    obtain ⟨ys,read,_⟩ := h.toView.row_read (listed g) at_
    dsimp only
    go wide.push_runs (x := x) (r := r) (own (tagged .Callee x :: arguments ys.val)
      (by simp [children,read]) (tagged .Callee x) List.mem_cons_self) inside as y next
    exact bundled at_ rfl next
  case Select x r' =>
    have at_ : r'.val < g.rows.val.length := by cases low with | ordinary t => exact t.2
    obtain ⟨ys,read,_⟩ := h.toView.row_read (listed g) at_
    dsimp only
    go wide.push_runs (x := x) (r := r)
      (own (tagged .Selected x :: ys.val.map (tagged .Selector))
        (by simp [children,read]) (tagged .Selected x) List.mem_cons_self) inside as y next
    exact bundled at_ rfl next
  case Number a =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop0 i F g r a w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop0.eq_def ..)
  case Text a b =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop1 i F g r a b w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop1.eq_def ..)
  case Boolean a =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop2 i F g r a w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop2.eq_def ..)
  case Empty =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop3 i F g r w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop3.eq_def ..)
  case Read a =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop4 i F g r a w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop4.eq_def ..)
  case Parameter a =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop5 i F g r a w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop5.eq_def ..)
  case Hole =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop6 i F g r w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop6.eq_def ..)
  case Grace a b c =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop7 i F g r a b c w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop7.eq_def ..)
  case Dot a b c x y =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop8 i F g r a b c x y w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop8.eq_def ..)
  case Spread a b =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop9 i F g r a b w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop9.eq_def ..)
  case Unary a b =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop10 i F g r a b w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop10.eq_def ..)
  case Binary a b c =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop11 i F g r a b c w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop11.eq_def ..)
  case Comparison a b =>
    exact steps (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop12 i F g r a b w)
      (fun i F w => katlang_kernel.exposure.collect.Flow.descend_loop12.eq_def ..)

/-- A paid task has two entries and three places to give. -/
theorem taken_runs (v : Grows g s paths N F 0 0) {w : walk.Pending (graph.Node × exposure.Slot)}
    (wide : Wide Q F 0 w) :
    budget.Meter.spend F.clock 1#usize ⦃ paid u => After g s paths N F 0 0 {F with clock := u} ∧
      (paid = true → left u < left F.clock ∧ Grows g s paths N {F with clock := u} 2 4096 ∧
        Wide Q {F with clock := u} 3 w) ⦄ := by
  obtain ⟨⟨b,u⟩,run,plain,paid⟩ := finishes (v.spend_runs 1#usize)
  have one : (1#usize : Usize).val = 1 := rfl
  refine returns run ⟨plain,fun ok => ?_⟩
  obtain ⟨less,next⟩ := paid ok
  rw [one] at less next
  exact ⟨less,next.flow.weaken (by omega) (le_max_right 0 4096),wide.paid plain less⟩

/-- The next task is one of those that waited. -/
theorem pop_runs {w : walk.Pending (graph.Node × exposure.Slot)} (wide : Wide Q F z w) :
    walk.Pending.pop w ⦃ o y => Wide Q F z y ∧ ∀ x, o = some x → Q x.1 ∧
      x.2.val < F.sets.val.length ⦄ := by
  obtain ⟨m,stack,fits⟩ := wide
  obtain ⟨⟨o,y⟩,run,rest,hit⟩ := finishes (SourceScheduledSettlement.pop_runs stack)
  exact returns run ⟨⟨m,rest,fits⟩,fun x eq => (hit x eq).1⟩

/-- A walk starts with an empty stack. -/
theorem first_runs (Q : graph.Node → Prop) (v : Grows g s paths N F j d) :
    walk.Pending.new (graph.Node × exposure.Slot) ⦃ w => Wide Q F 1 w ⦄ := by
  obtain ⟨w,run,none⟩ := finishes (stack_new (Queued Q F))
  obtain ⟨k,_,fits⟩ := v.low
  have := v.room
  exact returns run ⟨0,none,by omega⟩

/-- The walk ends because every task is paid. -/
private theorem expression_steps (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (l : Nat) : ∀ {F : Access.Flow},
      Grows g s paths N F 0 0 → left F.clock < l →
        ∀ {w : walk.Pending (graph.Node × exposure.Slot)}, Wide (Stored g) F 0 w →
          katlang_kernel.exposure.collect.Flow.expression_loop w F g s f map i
            ⦃ t => After g s paths N F 0 0 t ⦄ := by
  induction l with
  | zero => exact fun _ bound => absurd bound (Nat.not_lt_zero _)
  | succ l ih =>
    intro F v bound w wide
    rw [katlang_kernel.exposure.collect.Flow.expression_loop.eq_def]
    go pop_runs wide as ⟨o,y⟩ ⟨rest,hit⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl v.still
    | some x =>
      obtain ⟨node,r⟩ := x
      obtain ⟨low,inside⟩ := hit _ rfl
      dsimp only at low inside ⊢
      simp only [uncurry_apply_pair]
      go taken_runs v rest as ⟨b,u⟩ ⟨plain,paid⟩
      simp only [uncurry_apply_pair]
      cases b with
      | false => exact returns rfl plain
      | true =>
        obtain ⟨less,good,room⟩ := paid rfl
        simp only [↓reduceIte]
        go stored_runs low as e read
        have term := h.terms e (List.mem_of_getElem? read)
        have again {T : Access.Flow} {y : walk.Pending (graph.Node × exposure.Slot)} {j d z : Nat}
            (a : After g s paths N {F with clock := u} j d T) (next : Wide (Stored g) T z y) :
            katlang_kernel.exposure.collect.Flow.expression_loop y T g s f map i
              ⦃ t => After g s paths N F 0 0 t ⦄ := by
          have fewer : left T.clock ≤ left u := a.spent
          obtain ⟨t,run,last⟩ := finishes (ih (a.flow.weaken (Nat.zero_le j) (Nat.zero_le d))
            (by omega) (next.weaken (Nat.zero_le z)))
          exact returns run (plain.then ((a.weaken (Nat.zero_le j) (Nat.zero_le d)).then last))
        have down (term : Host.Storage.TermAddress g g.bodies.val.length e.term) :
            (do
              let (T,y) ← katlang_kernel.exposure.collect.Flow.descend {F with clock := u} g i r e.term y
              katlang_kernel.exposure.collect.Flow.expression_loop y T g s f map i)
              ⦃ t => After g s paths N F 0 0 t ⦄ := by
          go descend_runs h good site inside term (Q := Stored g)
            (fun ys ordered x hit => (by
              obtain ⟨xs,eq,_,all⟩ := h.children_listed (listed g) term
              cases Option.some.inj (ordered.symm.trans eq)
              exact all x hit)) room as ⟨t,y⟩ ⟨next,more⟩
          simp only [uncurry_apply_pair]
          exact again next more
        cases eq : e.term
        case Read x =>
          dsimp only
          go h.selection_runs low as q ok
          have named (q : «structure».Resolution) (ok : Selected p q) :
              (do
                let T ← katlang_kernel.exposure.paths.Flow.opened_name {F with clock := u} g s i r q
                katlang_kernel.exposure.collect.Flow.expression_loop y T g s f map i)
                ⦃ t => After g s paths N F 0 0 t ⦄ := by
            go name_runs h good site inside ok as t next
            exact again next (room.after next)
          cases q
          case Direct x =>
            dsimp only
            go member_read h good ok inside as t next
            exact again next (room.after next)
          all_goals exact named _ ok
        case Parameter x =>
          dsimp only [exposure.collect.Flow.parameter]
          go parameter_runs h (h.ground.climb i site) (good.weaken le_rfl (Nat.zero_le _))
            inside x as t next
          exact again next (room.after next)
        case Dot a k o args b =>
          obtain ⟨one,two,three⟩ := h.dot_low read eq
          dsimp only
          go h.at_runs low as q _
          refine via (fun _ => True) (by quick) fun d _ => ?_
          refine via (fun x : Access.Flow × walk.Pending (graph.Node × exposure.Slot) =>
            After g s paths N {F with clock := u} 2 4096 x.1 ∧ Wide (Stored g) x.1 1 x.2) ?_ ?_
          · split
            · unfold katlang_kernel.exposure.paths.Flow.path
              simp only [uncurry_apply_pair]
              go trail_runs h good site inside low .Value as t next
              exact returns rfl ⟨next,(room.after next).weaken (by omega)⟩
            · go room.push_runs (x := a) one inside as y next
              refine via (fun _ => True) (by unfold exposure.collect.reads_fallback; quick)
                fun d _ => ?_
              refine via (fun y : walk.Pending (graph.Node × exposure.Slot) =>
                Wide (Stored g) {F with clock := u} 1 y) ?_ fun y last => ?_
              · split
                · exact next.push_runs (x := b) two inside
                · exact returns rfl (next.weaken (by omega))
              · exact returns rfl ⟨good.still,last⟩
          · rintro ⟨t,y⟩ ⟨next,more⟩
            simp only [uncurry_apply_pair]
            cases args with
            | none => exact again next more
            | some args =>
              obtain ⟨xs,row,_,all⟩ := h.toView.row_read (listed g) (three args rfl)
              dsimp only
              go bundle_runs h next.flow site (inside.trans_le next.size) row all more
                as ⟨x,y⟩ ⟨last,full⟩
              simp only [uncurry_apply_pair]
              exact again (next.then last) full
        all_goals
          rw [eq] at down
          exact down (eq ▸ term)

/-- One written expression is collected within the clock. -/
theorem expression_runs (h : Mapped p g s f map) (v : Grows g s paths N F 0 0)
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {r : exposure.Slot}
    (inside : r.val < F.sets.val.length) {x : graph.Node} (low : x.val < g.nodes.val.length) :
    katlang_kernel.exposure.collect.Flow.expression F g s f map (i,r) x
      ⦃ t => After g s paths N F 0 0 t ⦄ := by
  unfold katlang_kernel.exposure.collect.Flow.expression
  simp only [uncurry_apply_pair]
  go first_runs (Stored g) v as w none
  go none.push_runs (x := x) low inside as w one
  exact expression_steps h site _ v (Nat.lt_succ_self _) one

end RustM4.Configured.SourceCollecting
