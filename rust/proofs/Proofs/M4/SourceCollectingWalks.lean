import Proofs.M4.SourceCollectingMoves
import Proofs.M4.SourceScheduledReadingsHeaps
import Proofs.M4.SourceScheduledReadingsStructure

/-! The state of the metered check. Each unit that its clock still grants is
good for one read, one list, one refusal, one path and two tasks. A list is
paid before its first item waits, so no bound on the lists is needed. -/

namespace RustM4.Configured.SourceCollecting.Checker

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored rowed
open SourceScheduledReadings (Stored Ending Ranked Held Pile Nested Parts rowed insert_any
  nested_head_runs before_runs)
open exposure.checks (Task Denied)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : exposure.checks.Walk} {P n b d e u h k l : Nat}
  {id site owner : graph.Instance} {w : walk.Pending Task} {t : Task}

/-- The program of the walk. At most `P` paths start. -/
structure Walked (p g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (map : overlay.Map) (a : exposure.Exposure) (P : Nat) : Prop where
  view : Mapped p g s f map
  ends : Ending g
  few : g.bodies.val.length * 3 < Usize.max
  cap : P ≤ Usize.max
  tree : Ranked g a
  fit : g.nodes.val.length + 1 ≤ Usize.max
  silent : ∀ b ∈ g.bodies.val, rowed b.kind = false → ∀ v, g.rows.val[b.output.val]? = some v →
    v.val = []

/-- A task over parts of the program that nest. -/
def Tasked (g : graph.Graph) (t : Task) : Prop := ∃ h, Held g h t

/-- The tasks that wait. Each of `l` units is good for two more, and `u`
more may wait unpaid. -/
def Waits (g : graph.Graph) (l u : Nat) (w : walk.Pending Task) : Prop :=
  ∃ c, Pile (Tasked g) Usize.max c w ∧ c + 2 * l + u ≤ Usize.max

private theorem Waits.push_runs (r : Waits g l (u+1) w) (ok : Tasked g t) :
    walk.Pending.push w t ⦃ z => Waits g l u z ⦄ := by
  obtain ⟨c,pile,room⟩ := r
  obtain ⟨z,run,next⟩ := finishes (pile.push_runs ok (by omega) le_rfl)
  exact returns run ⟨c+1,next,by omega⟩

/-- What the walk may still add beside the units of its clock: `n` reads,
`b` lists, `d` refusals, `e` paths and `u` tasks. -/
structure Going (g : graph.Graph) (P n b d e u : Nat) (x : exposure.checks.Walk) : Prop where
  bodies : SourceScheduledReadings.Kept x.bodies g.bodies.val.length 1
  nodes : Aligned x.nodes ∧ x.nodes.entries.val.length + left x.paths.clock + n ≤ Usize.max
  bundles : Aligned x.bundles ∧ x.bundles.entries.val.length + left x.paths.clock + b ≤ Usize.max
  targets : Aligned x.targets
  denied : x.denied.val.length + left x.paths.clock + d ≤ Usize.max
  reads : ∀ y ∈ x.denied.val, Stored g y.read
  paths : Calm g P e x.paths
  work : Waits g (left x.paths.clock) u x.work

/-- The state after a call, whose clock has not gone up. -/
structure Went (g : graph.Graph) (P n b d e u : Nat) (x y : exposure.checks.Walk) : Prop where
  going : Going g P n b d e u y
  down : left y.paths.clock ≤ left x.paths.clock

/-- Two calls, one after the other. -/
theorem Went.trans {z : exposure.checks.Walk} {n' b' d' e' u' : Nat}
    (one : Went g P n' b' d' e' u' x y) (two : Went g P n b d e u y z) :
    Went g P n b d e u x z := ⟨two.going,two.down.trans one.down⟩

/-- Room that is not used may be given back. -/
theorem Going.less {n' b' d' e' u' : Nat} (o : Going g P n b d e u x) (one : n' ≤ n) (two : b' ≤ b)
    (three : d' ≤ d) (four : e' ≤ e) (five : u' ≤ u) : Going g P n' b' d' e' u' x := by
  obtain ⟨c,pile,room⟩ := o.work
  exact ⟨o.bodies,⟨o.nodes.1,by have := o.nodes.2; omega⟩,
    ⟨o.bundles.1,by have := o.bundles.2; omega⟩,o.targets,by have := o.denied; omega,o.reads,
    o.paths.weaken four,c,pile,by omega⟩

/-- A state that no call has changed. -/
theorem Going.went (o : Going g P n b d e u x) : Went g P n b d e u x x := ⟨o,le_rfl⟩

/-- `k` paid units grant their share of every table. -/
theorem Going.paid (o : Going g P n b d e u x) {m : budget.Meter} {k : Nat}
    (le : left m + k ≤ left x.paths.clock) :
    Went g P (n+k) (b+k) (d+k) (e+k) (u+2*k) x {x with paths := {x.paths with clock := m}} := by
  obtain ⟨c,pile,room⟩ := o.work
  exact ⟨⟨o.bodies,⟨o.nodes.1,by have := o.nodes.2; dsimp only; omega⟩,
    ⟨o.bundles.1,by have := o.bundles.2; dsimp only; omega⟩,o.targets,
    by have := o.denied; dsimp only; omega,o.reads,o.paths.paid le,c,pile,by dsimp only; omega⟩,
    by dsimp only; omega⟩

private theorem Going.clock (o : Going g P n b d e u x) {m : budget.Meter}
    (le : left m ≤ left x.paths.clock) :
    Went g P n b d e u x {x with paths := {x.paths with clock := m}} := o.paid (k := 0) le

/-- New tasks replace the old ones. -/
theorem Going.task {v : Nat} (o : Going g P n b d e u x) (r : Waits g (left x.paths.clock) v w) :
    Going g P n b d e v {x with work := w} :=
  ⟨o.bodies,o.nodes,o.bundles,o.targets,o.denied,o.reads,o.paths,r⟩

/-- One more task waits. -/
theorem Going.push_runs (o : Going g P n b d e (u+1) x) (ok : Tasked g t) :
    walk.Pending.push x.work t ⦃ w => Going g P n b d e u {x with work := w} ⦄ := by
  obtain ⟨z,run,next⟩ := finishes (o.work.push_runs ok)
  exact returns run (o.task next)

/-- New paths replace the old ones. -/
theorem Going.path {j : Nat} (o : Going g P n b d e u x) {z : exposure.crossing.Crossings}
    (ok : Calm g P j z) (le : left z.clock ≤ left x.paths.clock) :
    Went g P n b d j u x {x with paths := z} := by
  obtain ⟨c,pile,room⟩ := o.work
  exact ⟨⟨o.bodies,⟨o.nodes.1,by have := o.nodes.2; dsimp only; omega⟩,
    ⟨o.bundles.1,by have := o.bundles.2; dsimp only; omega⟩,o.targets,
    by have := o.denied; dsimp only; omega,o.reads,ok,c,pile,by dsimp only; omega⟩,le⟩

private theorem Going.bundle (o : Going g P n (b+1) d e u x) {t : scope.Index Unit} (ok : Aligned t)
    (count : t.entries.val.length ≤ x.bundles.entries.val.length + 1) :
    Going g P n b d e u {x with bundles := t} :=
  ⟨o.bodies,o.nodes,⟨ok,by have := o.bundles.2; dsimp only; omega⟩,o.targets,o.denied,o.reads,
    o.paths,o.work⟩

/-- One more read is noted. -/
theorem Going.node (o : Going g P (n+1) b d e u x) {t : scope.Index Unit} (ok : Aligned t)
    (count : t.entries.val.length ≤ x.nodes.entries.val.length + 1) :
    Going g P n b d e u {x with nodes := t} :=
  ⟨o.bodies,⟨ok,by have := o.nodes.2; dsimp only; omega⟩,o.bundles,o.targets,o.denied,o.reads,
    o.paths,o.work⟩

private theorem one : (1#usize : Usize).val = 1 := rfl

private theorem down {i : Usize} {j : Nat} (eq : i.val = j+1) :
    (core.num.Usize.saturating_sub i 1#usize).val = j := by
  rw [RustM3.sub_val,one]
  omega

private theorem item {α : Type} {xs : List α} {j : Nat} (low : j < xs.length) :
    ∃ y, xs[j]? = some y := ⟨_,List.getElem?_eq_getElem low⟩

private theorem rows_loop (low : site.val < g.bodies.val.length) {items : Slice graph.Node}
    (each : ∀ n ∈ items.val, ∃ h, Nested g h (.inr n)) :
    ∀ j (i : Usize) (w : walk.Pending Task), i.val = j → j ≤ items.val.length →
      Waits g l (u+j) w → exposure.checks.Walk.rows_loop w site items i ⦃ z => Waits g l u z ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i w eq _ r
    rw [exposure.checks.Walk.rows_loop.eq_def]
    split
    · next more => exact absurd more (by scalar_tac)
    · exact returns rfl r
  | succ j ih =>
    intro i w eq le r
    rw [exposure.checks.Walk.rows_loop.eq_def]
    split
    · simp only [lift,bind_ok]
      have less := down eq
      go get_runs _ _ as o same
      obtain ⟨n,read⟩ := item (xs := items.val) (j := j) (by omega)
      rw [less,read] at same
      subst same
      dsimp only
      obtain ⟨h,ok⟩ := each n (List.mem_of_getElem? read)
      go Waits.push_runs (u := u+j) r (t := .Expression site n) ⟨h,low,ok⟩ as z next
      exact ih _ z less (by omega) next
    · next no => exact absurd (by scalar_tac) no

/-- The items of one row at one site. -/
theorem rows_runs (o : Going g P n (b+1) d e u x) (low : site.val < g.bodies.val.length)
    {row : graph.Rows} (stored : row.val < g.rows.val.length)
    (each : ∀ v, g.rows.val[row.val]? = some v → ∀ n ∈ v.val, ∃ h, Nested g h (.inr n)) :
    katlang_kernel.exposure.checks.Walk.rows x g site row ⦃ y => Went g P n b d e u x y ⦄ := by
  have room := o.bundles.2
  unfold katlang_kernel.exposure.checks.Walk.rows
  go insert_any o.bundles.1 site row () (by omega) as ⟨fresh,t⟩ ⟨ok,old,new⟩
  simp only [uncurry_apply_pair]
  have next : Going g P n b d e u {x with bundles := t} := o.bundle ok (by
    cases fresh with
    | false => rw [old rfl]; exact Nat.le_succ _
    | true => rw [(new rfl).2.1,List.length_append]; exact le_rfl)
  split
  · go bundle_runs stored as xs ⟨v,read,same⟩
    go spent_runs x.paths.clock (Slice.len xs) as ⟨b1,m⟩ ⟨later,_,less⟩
    simp only [uncurry_apply_pair]
    split
    case isFalse => exact returns rfl ⟨(next.clock later.left).going,later.left⟩
    next paid =>
    have less := less paid
    have size : (Slice.len xs).val = xs.val.length := by simp
    have more := (next.paid (m := m) (k := xs.val.length) (by dsimp only; omega)).going.less
      (n' := n) (b' := b) (d' := d) (e' := e) (u' := u + xs.val.length)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    go rows_loop (u := u) (l := left m) low (items := xs) (by rw [same]; exact each v read)
      xs.val.length (Slice.len xs) x.work (by simp) le_rfl more.work as z left
    exact returns rfl ⟨more.task left,later.left⟩
  · exact returns rfl ⟨next,le_rfl⟩

private theorem contents_loop {v : alloc.vec.Vec graph.Arm}
    (each : ∀ z ∈ v.val, Nested g h (.inl z.body)) :
    ∀ j (i : Usize) (w : walk.Pending Task), i.val = j → j ≤ v.val.length → Waits g l (u+j) w →
      katlang_kernel.exposure.checks.Walk.contents_loop w v i ⦃ z => Waits g l u z ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i w eq _ r
    rw [katlang_kernel.exposure.checks.Walk.contents_loop.eq_def]
    split
    · next more => exact absurd more (by scalar_tac)
    · exact returns rfl r
  | succ j ih =>
    intro i w eq le r
    rw [katlang_kernel.exposure.checks.Walk.contents_loop.eq_def]
    split
    · simp only [lift,bind_ok]
      have less := down eq
      go get_runs _ _ as z same
      obtain ⟨n,read⟩ := item (xs := v.val) (j := j) (by omega)
      rw [deref_val,less,read] at same
      subst same
      dsimp only
      go Waits.push_runs (u := u+j) r (t := .Body n.body)
        ⟨h,each n (List.mem_of_getElem? read)⟩ as z next
      exact ih _ z less (by omega) next
    · next no => exact absurd (by scalar_tac) no

private theorem body_is {c : graph.Algorithm} (read : g.bodies.val[id.val]? = some c) :
    graph.Graph.body g id = .ok c := (Admit.body_iff ..).mpr read

private theorem contents_runs (z : Walked p g s f map a P) (o : Going g P n (b+1) d e (u+1) x)
    {c : graph.Algorithm} (read : g.bodies.val[id.val]? = some c) (inner : Parts g h c) :
    katlang_kernel.exposure.checks.Walk.contents x g id ⦃ y => Went g P n b d e u x y ⦄ := by
  have mem := List.mem_of_getElem? read
  have low : id.val < g.bodies.val.length := (List.getElem?_eq_some_iff.mp read).choose
  have stored := (z.view.bodies c mem).2.1
  have idle : Going g P n b d e (u+1) x := o.less le_rfl (Nat.le_succ b) le_rfl le_rfl le_rfl
  unfold katlang_kernel.exposure.checks.Walk.contents
  rw [body_is read,bind_ok]
  cases eq : c.kind
  case Family =>
    dsimp only
    go spent_runs x.paths.clock (alloc.vec.Vec.len c.arms) as ⟨b1,m⟩ ⟨later,_,less⟩
    simp only [uncurry_apply_pair]
    split
    case isFalse =>
      exact returns rfl ⟨(idle.clock later.left).going.less le_rfl le_rfl le_rfl le_rfl
        (Nat.le_succ u),later.left⟩
    next paid =>
    have less := less paid
    have size : (alloc.vec.Vec.len c.arms).val = c.arms.val.length := by simp
    have more := (idle.paid (m := m) (k := c.arms.val.length) (by omega)).going.less
      (n' := n) (b' := b) (d' := d) (e' := e) (u' := u + c.arms.val.length)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    go contents_loop (u := u) (l := left m) (inner.arms eq) c.arms.val.length
      (alloc.vec.Vec.len c.arms) x.work (by simp) le_rfl more.work as z left
    exact returns rfl ⟨more.task left,later.left⟩
  case Alias t v w =>
    dsimp only
    go idle.push_runs (t := .Expression id t) ⟨h,low,inner.target t v w eq⟩ as z next
    exact returns rfl ⟨next,le_rfl⟩
  all_goals
    exact rows_runs (o.less le_rfl le_rfl le_rfl le_rfl (Nat.le_succ u)) low stored
      fun v at_ n hit => ⟨h,inner.output (by rw [eq]; rfl) v at_ n hit⟩

/-- The rows of a holder wait at the body that declares it. Only the empty
output of an alias or a family has no part in the nesting. -/
private theorem declaration_runs (z : Walked p g s f map a P) (o : Going g P n (b+1) d e (u+1) x)
    (low : owner.val < g.bodies.val.length) (inner : Nested g h (.inl id)) :
    katlang_kernel.exposure.checks.Walk.declaration x g owner id ⦃ y => Went g P n b d e u x y ⦄ := by
  obtain ⟨j,c,_,read,parts⟩ := inner.parts
  have mem := List.mem_of_getElem? read
  have stored := (z.view.bodies c mem).2.1
  unfold katlang_kernel.exposure.checks.Walk.declaration
  rw [body_is read,bind_ok]
  refine via (fun _ => True) ?_ fun _ _ => ?_
  · cases c.assignment with
    | none => quick
    | some v => cases v <;> quick
  split
  · exact rows_runs (o.less le_rfl le_rfl le_rfl le_rfl (Nat.le_succ u)) low stored
      fun v at_ n hit => by
        cases kind : rowed c.kind with
        | true => exact ⟨j,parts.output kind v at_ n hit⟩
        | false => rw [z.silent c mem kind v at_] at hit; cases hit
  · go o.push_runs (t := .Body id) ⟨h,inner⟩ as v next
    exact returns rfl ⟨next.less le_rfl (Nat.le_succ b) le_rfl le_rfl le_rfl,le_rfl⟩

private theorem members_loop (z : Walked p g s f map a P) {v : alloc.vec.Vec graph.Member}
    (low : id.val < g.bodies.val.length) (inside : ∀ m ∈ v.val, m.val < p.members.val.length)
    (each : ∀ m ∈ v.val, ∀ q, g.members.val[m.val]? = some q → Nested g h (.inl q.body)) :
    ∀ j (i : Usize) (x : exposure.checks.Walk), i.val = j → j ≤ v.val.length →
      Going g P n (b+j) d e (u+j) x →
        katlang_kernel.exposure.checks.Walk.enter_loop0 x g id v i ⦃ y => Went g P n b d e u x y ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i x eq _ o
    rw [katlang_kernel.exposure.checks.Walk.enter_loop0.eq_def]
    split
    · next more => exact absurd more (by scalar_tac)
    · exact returns rfl o.went
  | succ j ih =>
    intro i x eq le o
    rw [katlang_kernel.exposure.checks.Walk.enter_loop0.eq_def]
    split
    · simp only [lift,bind_ok]
      have less := down eq
      go get_runs _ _ as r0 same
      obtain ⟨m0,read⟩ := item (xs := v.val) (j := j) (by omega)
      rw [deref_val,less,read] at same
      subst same
      dsimp only
      have mem := List.mem_of_getElem? read
      obtain ⟨v0,at_⟩ := item (xs := g.members.val) (j := m0.val)
        (by rw [z.view.members]; exact inside m0 mem)
      rw [(Admit.property_iff ..).mpr at_,bind_ok]
      go declaration_runs (b := b+j) (u := u+j) z o low (each m0 mem v0 at_) as y one
      obtain ⟨y',run,two⟩ := finishes (ih _ y less (by omega) one.going)
      exact returns run (one.trans two)
    · next no => exact absurd (by scalar_tac) no

private theorem blocks_loop {items : Slice graph.Node}
    (each : ∀ n ∈ items.val, Nested g h (.inr n)) :
    ∀ j (i : Usize) (x : exposure.checks.Walk), i.val = j → j ≤ items.val.length →
      Going g P n b d e (u+j) x →
        exposure.checks.Walk.enter_loop1 x g items i ⦃ y => Went g P n b d e u x y ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i x eq _ o
    rw [exposure.checks.Walk.enter_loop1.eq_def]
    split
    · next more => exact absurd more (by scalar_tac)
    · exact returns rfl o.went
  | succ j ih =>
    intro i x eq le o
    rw [exposure.checks.Walk.enter_loop1.eq_def]
    split
    · simp only [lift,bind_ok]
      have less := down eq
      go get_runs _ _ as r0 same
      obtain ⟨m0,read⟩ := item (xs := items.val) (j := j) (by omega)
      rw [less,read] at same
      subst same
      dsimp only
      go nested_head_runs (each m0 (List.mem_of_getElem? read)) as top ok
      go stored_runs ok.low_node as t at_
      have skip := ih _ x less (by omega) (o.less le_rfl le_rfl le_rfl le_rfl (by omega))
      cases eq1 : t.term
      case Block i1 =>
        dsimp only
        have inner : ∃ h, Nested g h (.inl i1) := by
          cases ok with
          | @node j0 _ b0 xs read0 _ _ block =>
            cases Option.some.inj (at_.symm.trans read0)
            exact ⟨_,block i1 eq1⟩
        go Going.push_runs (u := u+j) o (t := .Body i1) inner as v next
        obtain ⟨y,run,ok⟩ := finishes (ih _ {x with work := v} less (by omega) next)
        exact returns run ⟨ok.going,ok.down⟩
      all_goals exact skip
    · next no => exact absurd (by scalar_tac) no

private theorem openings_loop (low : id.val < g.bodies.val.length)
    {items : Slice graph.Node} (each : ∀ n ∈ items.val, Nested g h (.inr n)) :
    ∀ j (i : Usize) (x : exposure.checks.Walk), i.val = j → j ≤ items.val.length →
      Going g P n b d e (u+j) x →
        exposure.checks.Walk.enter_loop2 x id items i ⦃ y => Went g P n b d e u x y ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i x eq _ o
    rw [exposure.checks.Walk.enter_loop2.eq_def]
    split
    · next more => exact absurd more (by scalar_tac)
    · exact returns rfl o.went
  | succ j ih =>
    intro i x eq le o
    rw [exposure.checks.Walk.enter_loop2.eq_def]
    split
    · simp only [lift,bind_ok]
      have less := down eq
      go get_runs _ _ as r0 same
      obtain ⟨m0,read⟩ := item (xs := items.val) (j := j) (by omega)
      rw [less,read] at same
      subst same
      dsimp only
      go Going.push_runs (u := u+j) o (t := .Opening id m0)
        ⟨h,low,each m0 (List.mem_of_getElem? read)⟩ as v next
      obtain ⟨y,run,ok⟩ := finishes (ih _ {x with work := v} less (by omega) next)
      exact returns run ⟨ok.going,ok.down⟩
    · next no => exact absurd (by scalar_tac) no

/-- A body enters once, with everything that it declares. Its properties and
the targets that it opens are paid before the first one waits. -/
theorem enters_runs (z : Walked p g s f map a P) (o : Going g P n (b+1) d e (u+1) x)
    (inner : Nested g h (.inl id)) :
    katlang_kernel.exposure.checks.Walk.enter x g s id ⦃ y => Went g P n b d e u x y ⦄ := by
  obtain ⟨j,c,_,read,parts⟩ := inner.parts
  have mem := List.mem_of_getElem? read
  have low : id.val < g.bodies.val.length := (List.getElem?_eq_some_iff.mp read).choose
  have few := z.few
  have idle : Going g P n b d e u x :=
    o.less le_rfl (Nat.le_succ b) le_rfl le_rfl (Nat.le_succ u)
  unfold katlang_kernel.exposure.checks.Walk.enter
  go before_runs s id as b0 _
  split
  · exact returns rfl idle.went
  go o.bodies.insert_runs (b := 0#usize) () low (by simp) (by omega) as ⟨fresh,t⟩ ⟨kept,_⟩
  simp only [uncurry_apply_pair]
  have next : ∀ {b' u' : Nat}, Going g P n b' d e u' x →
      Going g P n b' d e u' {x with bodies := t} := fun o =>
    ⟨kept,o.nodes,o.bundles,o.targets,o.denied,o.reads,o.paths,o.work⟩
  split
  swap
  · exact returns rfl ⟨next idle,le_rfl⟩
  go contents_runs (x := {x with bodies := t}) z (next o) read parts as x1 ⟨fine,less⟩
  have one : Went g P n b d e u x x1 := ⟨fine,less⟩
  rw [body_is read,bind_ok]
  go bundle_runs (z.view.bodies c mem).1 as xs ⟨v,at_,same⟩
  have each : ∀ n ∈ xs.val, Nested g j (.inr n) := by rw [same]; exact parts.opens v at_
  have size : (alloc.vec.Vec.len c.properties).val = c.properties.val.length := by simp
  have size' : (Slice.len xs).val = xs.val.length := by simp
  go spent_runs x1.paths.clock (alloc.vec.Vec.len c.properties) as ⟨b1,m⟩ ⟨later,_,less⟩
  simp only [uncurry_apply_pair]
  split
  case isFalse => exact returns rfl (one.trans (one.going.clock later.left))
  next paid =>
  have less := less paid
  go spent_runs m (Slice.len xs) as ⟨b2,m1⟩ ⟨later',_,less'⟩
  simp only [uncurry_apply_pair]
  split
  case isFalse =>
    exact returns rfl (one.trans (one.going.clock (later'.left.trans later.left)))
  next paid' =>
  have less' := less' paid'
  have two := one.going.paid (m := m1) (k := c.properties.val.length + xs.val.length) (by omega)
  have full := two.going.less (n' := n) (b' := b + c.properties.val.length) (d' := d) (e' := e)
    (u' := u + xs.val.length + xs.val.length + c.properties.val.length)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  go members_loop (u := u + xs.val.length + xs.val.length) (b := b) z low (z.view.declared c mem)
    parts.members c.properties.val.length (alloc.vec.Vec.len c.properties)
    {x1 with paths := {x1.paths with clock := m1}} size le_rfl full as x2 three
  go blocks_loop (u := u + xs.val.length) each xs.val.length (Slice.len xs) x2 size' le_rfl
    three.going as x3 four
  obtain ⟨y,run,five⟩ := finishes (openings_loop (u := u) low each xs.val.length (Slice.len xs) x3
    size' le_rfl four.going)
  exact returns run ((one.trans two).trans ((three.trans four).trans five))

end RustM4.Configured.SourceCollecting.Checker
