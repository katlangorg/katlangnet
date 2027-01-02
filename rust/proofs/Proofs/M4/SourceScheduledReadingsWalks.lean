import Proofs.M4.SourceScheduledReadingsHeaps
import Proofs.M4.SourceScheduledReadingsStructure
import Proofs.M4.SourceScheduledReadingsEntries
import Proofs.M4.SourceExposureCharges

/-! The walk enters a body, a bundle and a read at one site only once. The
clock pays for every read and every refusal. The entries of a body bring
their own bundles, which the bodies still to come pay for. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored rowed
open exposure.checks (Task Denied Walk)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : Walk} {P m k l q h u n b d e c : Nat}
  {id site owner : graph.Instance} {w : walk.Pending Task}

/-- The program of the walk. No list is longer than `l`, no body has more
than `q` properties, and no more than `P` paths start. -/
structure Walked (p g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (map : overlay.Map) (a : exposure.Exposure) (P m l q : Nat) : Prop where
  view : Mapped p g s f map
  ends : Ending g
  few : g.bodies.val.length * 3 < Usize.max
  cap : P ≤ Usize.max
  top : m ≤ Usize.max
  tree : Ranked g a
  fit : g.nodes.val.length + 1 ≤ Usize.max
  thin : Narrow g l
  broods : ∀ b ∈ g.bodies.val, b.properties.val.length ≤ q
  silent : ∀ b ∈ g.bodies.val, rowed b.kind = false → ∀ v, g.rows.val[b.output.val]? = some v →
    v.val = []

/-- The tasks that one body or one expression brings. -/
def reach (l q : Nat) : Nat := q * l + q + 3 * l + 1

/-- What the walk may still add. `n` reads, `b` bundles, `d` refusals and `e`
paths are paid. -/
structure Going (g : graph.Graph) (P n b d e : Nat) (x : Walk) : Prop where
  bodies : Kept x.bodies g.bodies.val.length 1
  nodes : Aligned x.nodes ∧ x.nodes.entries.val.length + n ≤ Usize.max
  bundles : Aligned x.bundles ∧ x.bundles.entries.val.length + b +
    owed x.bodies (fun i _ => 1 + brood g i) g.bodies.val.length 1 ≤ Usize.max
  targets : Aligned x.targets
  denied : x.denied.val.length + d ≤ Usize.max
  reads : ∀ y ∈ x.denied.val, Stored g y.read
  paths : Calm g P e x.paths

theorem Going.less {n' b' d' e' : Nat} (o : Going g P n b d e x) (one : n' ≤ n) (two : b' ≤ b)
    (three : d' ≤ d) (four : e' ≤ e) : Going g P n' b' d' e' x :=
  ⟨o.bodies,⟨o.nodes.1,by have := o.nodes.2; omega⟩,⟨o.bundles.1,by have := o.bundles.2; omega⟩,
    o.targets,by have := o.denied; omega,o.reads,o.paths.spend four⟩

theorem Going.task (o : Going g P n b d e x) (w : walk.Pending Task) :
    Going g P n b d e {x with work := w} :=
  ⟨o.bodies,o.nodes,o.bundles,o.targets,o.denied,o.reads,o.paths⟩

theorem Going.path (o : Going g P n b d e x) {z : exposure.crossing.Crossings} {j : Nat}
    (ok : Calm g P j z) : Going g P n b d j {x with paths := z} :=
  ⟨o.bodies,o.nodes,o.bundles,o.targets,o.denied,o.reads,ok⟩

theorem Going.bundle (o : Going g P n (b+1) d e x) {t : scope.Index Unit} (ok : Aligned t)
    (count : t.entries.val.length ≤ x.bundles.entries.val.length + 1) :
    Going g P n b d e {x with bundles := t} :=
  ⟨o.bodies,o.nodes,⟨ok,by have := o.bundles.2; dsimp only; omega⟩,o.targets,o.denied,o.reads,
    o.paths⟩

theorem Going.node (o : Going g P (n+1) b d e x) {t : scope.Index Unit} (ok : Aligned t)
    (count : t.entries.val.length ≤ x.nodes.entries.val.length + 1) :
    Going g P n b d e {x with nodes := t} :=
  ⟨o.bodies,⟨ok,by have := o.nodes.2; dsimp only; omega⟩,o.bundles,o.targets,o.denied,o.reads,
    o.paths⟩

private theorem one : (1#usize : Usize).val = 1 := rfl

private theorem down {i : Usize} {j : Nat} (eq : i.val = j+1) :
    (core.num.Usize.saturating_sub i 1#usize).val = j := by
  rw [RustM3.sub_val,one]
  omega

private theorem item {α : Type} {xs : List α} {j : Nat} (low : j < xs.length) :
    ∃ y, xs[j]? = some y := ⟨_,List.getElem?_eq_getElem low⟩

private theorem rows_loop (cap : m ≤ Usize.max) (low : site.val < g.bodies.val.length)
    {items : Slice graph.Node} (each : ∀ n ∈ items.val, Nested g h (.inr n)) :
    ∀ j (i : Usize) (w : walk.Pending Task), i.val = j → j ≤ items.val.length →
      Room g m k h (u+j) w → Walk.rows_loop w site items i ⦃ z => Room g m k h u z ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i w eq _ r
    rw [Walk.rows_loop.eq_def]
    split
    · next more => exact absurd more (by scalar_tac)
    · exact returns rfl r
  | succ j ih =>
    intro i w eq le r
    rw [Walk.rows_loop.eq_def]
    split
    · simp only [lift,bind_ok]
      have less := down eq
      go get_runs _ _ as o same
      obtain ⟨n,read⟩ := item (xs := items.val) (j := j) (by omega)
      rw [less,read] at same
      subst same
      dsimp only
      go Room.push_runs (u := u+j) r cap (t := .Expression site n)
        ⟨low,each n (List.mem_of_getElem? read)⟩ as z next
      exact ih _ z less (by omega) next
    · next no => exact absurd (by scalar_tac) no

/-- Member, arm and row visits can only change the clock of the
crossing state. A refusal survives all remaining visits. -/
structure PathCharge (x y : exposure.crossing.Crossings) : Prop where
  frame : y = {x with clock := y.clock}
  left : SourceScheduledChecks.left y.clock ≤ SourceScheduledChecks.left x.clock
  sticky : x.clock.failure ≠ none → y.clock.failure = x.clock.failure

namespace PathCharge

variable {x y z : exposure.crossing.Crossings}

theorem refl (x : exposure.crossing.Crossings) : PathCharge x x := ⟨rfl,le_rfl,fun _ => rfl⟩

theorem tick {amount paid t} (charge : WorkCharge x.clock amount paid t) :
    PathCharge x {x with clock := t} := ⟨rfl,charge.later.left,charge.sticky⟩

theorem trans (a : PathCharge x y) (b : PathCharge y z) : PathCharge x z := by
  refine ⟨b.frame.trans (congrArg (fun q : exposure.crossing.Crossings =>
    {q with clock := z.clock}) a.frame),b.left.trans a.left,?_⟩
  intro bad
  exact (b.sticky (by rw [a.sticky bad]; exact bad)).trans (a.sticky bad)

theorem same (h : PathCharge x y) (eq : y.clock = x.clock) : y = x :=
  h.frame.trans (by rw [eq])

theorem onward (h : PathCharge x y) : Onward x y := by
  refine ⟨?_,?_,?_,h.left⟩
  all_goals rw [h.frame]

end PathCharge

/-- Reusing a row is free. A new row is charged at its exact length
before any work is pushed, even if the list has length zero. -/
def RowResult (x : Walk) (g : graph.Graph) (site : graph.Instance) (row : graph.Rows)
    (y : Walk) : Prop :=
  ∃ fresh, scope.Index.insert x.bundles site row () = .ok (fresh,y.bundles) ∧
    (fresh = false → y = {x with bundles := y.bundles}) ∧
    (fresh = true → ∃ xs paid, graph.Graph.bundle_items g row = .ok xs ∧
      WorkCharge x.paths.clock (Slice.len xs) paid y.paths.clock ∧
      y = {x with work := y.work, bundles := y.bundles, paths := {x.paths with clock := y.paths.clock}} ∧
      (paid = true → Walk.rows_loop x.work site xs (Slice.len xs) = .ok y.work) ∧
      (paid = false → y.work = x.work))

/-- The items of one row at one site. -/
theorem wait_runs (cap : m ≤ Usize.max) (r : Room g m k h (u+l) x.work)
    (o : Going g P n (b+1) d e x) (low : site.val < g.bodies.val.length) {row : graph.Rows}
    (stored : row.val < g.rows.val.length) (thin : Narrow g l)
    (each : ∀ v, g.rows.val[row.val]? = some v → ∀ n ∈ v.val, Nested g h (.inr n)) :
    Walk.rows x g site row ⦃ y => Room g m k h u y.work ∧ Going g P n b d e y ∧
      PathCharge x.paths y.paths ∧ RowResult x g site row y ⦄ := by
  have room := o.bundles.2
  unfold Walk.rows
  obtain ⟨⟨fresh,t⟩,insert,ok,old,new⟩ :=
    finishes (insert_any o.bundles.1 site row () (by omega))
  rw [insert,bind_ok]
  simp only [uncurry_apply_pair]
  have next : Going g P n b d e {x with bundles := t} := o.bundle ok (by
    cases fresh with
    | false => rw [old rfl]; exact Nat.le_succ _
    | true => rw [(new rfl).2.1,List.length_append]; exact le_rfl)
  cases fresh
  · exact returns rfl ⟨r.less (by omega),next,.refl _,false,insert,fun _ => rfl,by simp⟩
  simp only [↓reduceIte]
  obtain ⟨xs,items,v,read,same⟩ := finishes (bundle_runs stored)
  obtain ⟨⟨paid,z⟩,run,bill⟩ := finishes (work_charge x.paths.clock (Slice.len xs))
  rw [items,bind_ok,run,bind_ok]
  have progress := next.path (o.paths.clock z)
  cases paid
  · exact returns rfl ⟨r.less (by omega),progress,.tick bill,true,insert,by simp,
      fun _ => ⟨xs,false,items,bill,rfl,by simp,fun _ => rfl⟩⟩
  have size := thin.rows v (List.mem_of_getElem? read)
  obtain ⟨w,pushed,less⟩ := finishes (rows_loop (u := u) cap low (items := xs)
    (by rw [same]; exact each v read) xs.val.length (Slice.len xs) x.work (by simp)
    le_rfl (r.less (by rw [same]; omega)))
  simp only [pushed,bind_ok]
  exact returns rfl ⟨less,progress.task w,.tick bill,true,insert,by simp,
    fun _ => ⟨xs,true,items,bill,rfl,fun _ => pushed,by simp⟩⟩

private theorem contents_loop (cap : m ≤ Usize.max) {v : alloc.vec.Vec graph.Arm}
    (each : ∀ z ∈ v.val, Nested g h (.inl z.body)) :
    ∀ j (i : Usize) (w : walk.Pending Task), i.val = j → j ≤ v.val.length →
      Room g m k h (u+j) w → Walk.contents_loop w v i ⦃ y => Room g m k h u y ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i w eq _ r
    rw [Walk.contents_loop.eq_def]
    split
    · next more => exact absurd more (by scalar_tac)
    · exact returns rfl r
  | succ j ih =>
    intro i w eq le r
    rw [Walk.contents_loop.eq_def]
    split
    · simp only [lift,bind_ok]
      have less := down eq
      go get_runs _ _ as z same
      obtain ⟨n,read⟩ := item (xs := v.val) (j := j) (by omega)
      rw [deref_val,less,read] at same
      subst same
      dsimp only
      go Room.push_runs (u := u+j) r cap (t := .Body n.body)
        (each n (List.mem_of_getElem? read)) as z next
      exact ih _ z less (by omega) next
    · next no => exact absurd (by scalar_tac) no

private theorem body_is {c : graph.Algorithm} (read : g.bodies.val[id.val]? = some c) :
    graph.Graph.body g id = .ok c := (Admit.body_iff ..).mpr read

theorem contents_runs (z : Walked p g s f map a P m l q) (r : Room g m k h (u+(l+1)) x.work)
    (o : Going g P n (b+1) d e x) {c : graph.Algorithm} (read : g.bodies.val[id.val]? = some c)
    (inner : Parts g h c) :
    Walk.contents x g id ⦃ y => Room g m k h u y.work ∧ Going g P n b d e y ∧
      PathCharge x.paths y.paths ⦄ := by
  have mem := List.mem_of_getElem? read
  have low : id.val < g.bodies.val.length := (List.getElem?_eq_some_iff.mp read).choose
  have stored := (z.view.bodies c mem).2.1
  unfold Walk.contents
  rw [body_is read,bind_ok]
  cases eq : c.kind
  case Family =>
    dsimp only
    have size := z.thin.arms c mem
    obtain ⟨⟨paid,t⟩,call,charge⟩ := finishes (work_charge x.paths.clock (alloc.vec.Vec.len c.arms))
    rw [call,bind_ok]
    have progress := (o.less le_rfl (Nat.le_succ b) le_rfl le_rfl).path (o.paths.clock t)
    cases paid
    · exact returns rfl ⟨r.less (by omega),progress,.tick charge⟩
    obtain ⟨w,run,next⟩ := finishes (contents_loop (u := u) z.top (inner.arms eq) c.arms.val.length
      (alloc.vec.Vec.len c.arms) x.work (by simp) le_rfl (r.less (by omega)))
    simp only [run,bind_ok]
    exact returns rfl ⟨next,progress.task w,.tick charge⟩

  case Alias t v w =>
    dsimp only
    go Room.push_runs (u := u+l) r z.top (t := .Expression id t) ⟨low,inner.target t v w eq⟩
      as z next
    exact returns rfl ⟨next.less (by omega),(o.less le_rfl (Nat.le_succ b) le_rfl le_rfl).task z,.refl _⟩
  all_goals
    obtain ⟨y,run,room,going,paid,_⟩ := finishes (wait_runs z.top (u := u) (r.less (by omega))
      o low stored z.thin (inner.output (by rw [eq]; rfl)))
    exact returns run ⟨room,going,paid⟩

theorem declaration_runs (z : Walked p g s f map a P m l q)
    (r : Room g m k h (u+(l+1)) x.work) (o : Going g P n (b+1) d e x)
    (low : owner.val < g.bodies.val.length) (inner : Nested g h (.inl id)) :
    Walk.declaration x g owner id ⦃ y => Room g m k h u y.work ∧ Going g P n b d e y ∧
      PathCharge x.paths y.paths ⦄ := by
  obtain ⟨j,c,height,read,parts⟩ := inner.parts
  have mem := List.mem_of_getElem? read
  have stored := (z.view.bodies c mem).2.1
  unfold Walk.declaration
  rw [body_is read,bind_ok]
  refine via (fun _ => True) ?_ fun _ _ => ?_
  · cases c.assignment with
    | none => quick
    | some v => cases v <;> quick
  split
  · obtain ⟨y,run,room,going,paid,_⟩ := finishes (wait_runs z.top (u := u) (r.less (by omega))
      o low stored z.thin fun v at_ n hit => by
      cases kind : rowed c.kind with
      | true => exact (parts.output kind v at_ n hit).raise (by omega)
      | false => rw [z.silent c mem kind v at_] at hit; cases hit)
    exact returns run ⟨room,going,paid⟩
  · go Room.push_runs (u := u+l) r z.top (t := .Body id) inner as v next
    exact returns rfl ⟨next.less (by omega),(o.less le_rfl (Nat.le_succ _) le_rfl le_rfl).task v,.refl _⟩

end RustM4.Configured.SourceScheduledReadings
