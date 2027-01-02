import Proofs.M4.SourceScheduledReadingsWalks

/-! One body of the walk. Its parts go onto the stack in reverse order, and
each of its parts nests one level less than the body. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored rowed
open exposure.checks (Task Denied Walk)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : Walk} {P m k l q h u n b d e c : Nat}
  {id site owner : graph.Instance} {w : walk.Pending Task}

private theorem one : (1#usize : Usize).val = 1 := rfl

private theorem down {i : Usize} {j : Nat} (eq : i.val = j+1) :
    (core.num.Usize.saturating_sub i 1#usize).val = j := by
  rw [RustM3.sub_val,one]
  omega

private theorem item {α : Type} {xs : List α} {j : Nat} (low : j < xs.length) :
    ∃ y, xs[j]? = some y := ⟨_,List.getElem?_eq_getElem low⟩

private theorem members_loop (z : Walked p g s f map a P m l q) {v : alloc.vec.Vec graph.Member}
    (low : id.val < g.bodies.val.length) (inside : ∀ m ∈ v.val, m.val < p.members.val.length)
    (each : ∀ m ∈ v.val, ∀ q, g.members.val[m.val]? = some q → Nested g h (.inl q.body)) :
    ∀ j (i : Usize) (x : Walk), i.val = j → j ≤ v.val.length →
      Room g m k h (u + j * (l+1)) x.work → Going g P n (b + j) d e x →
        Walk.enter_loop0 x g id v i ⦃ y => Room g m k h u y.work ∧ Going g P n b d e y ∧
          PathCharge x.paths y.paths ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i x eq _ r o
    rw [Walk.enter_loop0.eq_def]
    split
    · next more => exact absurd more (by scalar_tac)
    · exact returns rfl ⟨r.less (by omega),o,.refl _⟩
  | succ j ih =>
    intro i x eq le r o
    rw [Walk.enter_loop0.eq_def]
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
      go declaration_runs (u := u + j * (l+1)) (b := b + j) z
        (r.less (by rw [Nat.succ_mul]; omega)) o low (each m0 mem v0 at_) as y ⟨r',o',same⟩
      obtain ⟨y',run,r2,o2,same2⟩ := finishes (ih _ y less (by omega) r' o')
      exact returns run ⟨r2,o2,same.trans same2⟩
    · next no => exact absurd (by scalar_tac) no

private theorem blocks_loop (cap : m ≤ Usize.max) {items : Slice graph.Node}
    (each : ∀ n ∈ items.val, Nested g h (.inr n)) :
    ∀ j (i : Usize) (x : Walk), i.val = j → j ≤ items.val.length →
      Room g m k h (u+j) x.work → Going g P n b d e x →
        Walk.enter_loop1 x g items i ⦃ y => Room g m k h u y.work ∧ Going g P n b d e y ∧
          y.paths = x.paths ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i x eq _ r o
    rw [Walk.enter_loop1.eq_def]
    split
    · next more => exact absurd more (by scalar_tac)
    · exact returns rfl ⟨r,o,rfl⟩
  | succ j ih =>
    intro i x eq le r o
    rw [Walk.enter_loop1.eq_def]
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
      have skip := ih _ x less (by omega) (r.less (by omega)) o
      cases eq1 : t.term
      case Block i1 =>
        dsimp only
        have inner : Nested g h (.inl i1) := by
          cases ok with
          | @node j0 _ b0 xs read0 _ _ block =>
            cases Option.some.inj (at_.symm.trans read0)
            exact (block i1 eq1).raise (Nat.le_succ _)
        go Room.push_runs (u := u+j) r cap (t := .Body i1) inner as v next
        obtain ⟨y,run,ok⟩ := finishes (ih _ {x with work := v} less (by omega) next (o.task v))
        exact returns run ok
      all_goals exact skip
    · next no => exact absurd (by scalar_tac) no

private theorem openings_loop (cap : m ≤ Usize.max) (low : id.val < g.bodies.val.length)
    {items : Slice graph.Node} (each : ∀ n ∈ items.val, Nested g h (.inr n)) :
    ∀ j (i : Usize) (x : Walk), i.val = j → j ≤ items.val.length →
      Room g m k h (u+j) x.work → Going g P n b d e x →
        Walk.enter_loop2 x id items i ⦃ y => Room g m k h u y.work ∧ Going g P n b d e y ∧
          y.paths = x.paths ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i x eq _ r o
    rw [Walk.enter_loop2.eq_def]
    split
    · next more => exact absurd more (by scalar_tac)
    · exact returns rfl ⟨r,o,rfl⟩
  | succ j ih =>
    intro i x eq le r o
    rw [Walk.enter_loop2.eq_def]
    split
    · simp only [lift,bind_ok]
      have less := down eq
      go get_runs _ _ as r0 same
      obtain ⟨m0,read⟩ := item (xs := items.val) (j := j) (by omega)
      rw [less,read] at same
      subst same
      dsimp only
      go Room.push_runs (u := u+j) r cap (t := .Opening id m0)
        ⟨low,each m0 (List.mem_of_getElem? read)⟩ as v next
      obtain ⟨y,run,ok⟩ := finishes (ih _ {x with work := v} less (by omega) next (o.task v))
      exact returns run ok
    · next no => exact absurd (by scalar_tac) no

/-- A body enters once, with everything that it declares. -/
theorem enters_runs (z : Walked p g s f map a P m l q) (r : Room g m k h (reach l q) x.work)
    (o : Going g P n b d e x) (inner : Nested g (h+1) (.inl id)) :
    Walk.enter x g s id ⦃ y => Room g m k h 0 y.work ∧ Going g P n b d e y ∧
      PathCharge x.paths y.paths ⦄ := by
  obtain ⟨j,c,height,read,parts⟩ := inner.parts
  obtain rfl : h = j := by omega
  have mem := List.mem_of_getElem? read
  have low : id.val < g.bodies.val.length := (List.getElem?_eq_some_iff.mp read).choose
  have size : brood g id.val = c.properties.val.length := by simp [brood,read]
  have many := z.broods c mem
  have few := z.few
  unfold Walk.enter
  go before_runs s id as b0 _
  split
  · exact returns rfl ⟨r.less (Nat.zero_le _),o,.refl _⟩
  go o.bodies.insert_runs (b := 0#usize) () low (by simp) (by omega) as ⟨fresh,t⟩ ⟨kept,old,new⟩
  simp only [uncurry_apply_pair]
  split
  · next yes =>
    have less := (new yes).2 fun i _ => 1 + brood g i
    have total := o.bundles.2
    have next : Going g P n (b + c.properties.val.length + 1) d e {x with bodies := t} := by
      refine ⟨kept,o.nodes,⟨o.bundles.1,?_⟩,o.targets,o.denied,o.reads,o.paths⟩
      dsimp only at less ⊢
      omega
    have sum : c.properties.val.length * (l+1) ≤ q * l + q :=
      (Nat.mul_le_mul_right _ many).trans (by rw [Nat.mul_succ])
    unfold reach at r
    go contents_runs (x := {x with bodies := t})
      (u := 2 * l + c.properties.val.length * (l+1)) z (r.less (by omega)) next read parts
      as x1 ⟨r1,o1,same1⟩
    rw [(Admit.body_iff ..).mpr read,bind_ok]
    go bundle_runs (z.view.bodies c mem).1 as xs ⟨v,at_,same⟩
    go work_charge x1.paths.clock (alloc.vec.Vec.len c.properties) as ⟨props,first⟩ paid
    simp only [uncurry_apply_pair]
    have moved := same1.trans (.tick paid)
    have fewer : Going g P n b d e x1 := o1.less le_rfl (by omega) le_rfl le_rfl
    cases props
    · exact returns rfl ⟨r1.less (Nat.zero_le _),fewer.path (o1.paths.clock first),moved⟩
    simp only [↓reduceIte]
    go work_charge first (Slice.len xs) as ⟨openings,second⟩ charged
    simp only [uncurry_apply_pair]
    have advanced := moved.trans (.tick charged)
    cases openings
    · exact returns rfl ⟨r1.less (Nat.zero_le _),fewer.path (o1.paths.clock second),advanced⟩
    simp only [↓reduceIte]
    go members_loop (u := 2 * l) (b := b) z low (z.view.declared c mem) parts.members
      c.properties.val.length (alloc.vec.Vec.len c.properties)
      {x1 with paths := {x1.paths with clock := second}} (by simp) le_rfl r1
      (o1.path (o1.paths.clock second)) as x2 ⟨r2,o2,same2⟩

    have short := z.thin.rows v (List.mem_of_getElem? at_)
    have each : ∀ n ∈ xs.val, Nested g h (.inr n) := by rw [same]; exact parts.opens v at_
    rw [← same] at short
    go blocks_loop (u := l) z.top each xs.val.length (Slice.len xs) x2 (by simp) le_rfl
      (r2.less (by omega)) o2 as x3 ⟨r3,o3,same3⟩
    obtain ⟨y,run,r4,o4,same4⟩ := finishes (openings_loop (u := 0) z.top low each xs.val.length
      (Slice.len xs) x3 (by simp) le_rfl (r3.less (by omega)) o3)
    refine returns run ⟨r4,o4,?_⟩
    rw [same4,same3]
    exact advanced.trans same2
  · next no =>
    have same := old (by simpa using no)
    subst same
    exact returns rfl ⟨r.less (Nat.zero_le _),o,.refl _⟩

end RustM4.Configured.SourceScheduledReadings
