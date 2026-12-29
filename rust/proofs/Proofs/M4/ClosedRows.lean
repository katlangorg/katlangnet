import Relations.M4.ClosedRows
import Proofs.M4.RoleSequence
import Proofs.M4.RegionGate

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature RustM2

variable {g : graph.Graph} {refs : References} {m : Inputs} {xs : List Read}
    {s : signature.Selection} {clock : budget.Meter} {b : graph.Algorithm}
    {id : graph.Instance} {l : scope.Level}

/-- The none arm of System.key must still store the complete row. -/
theorem closed_reader (stored : g.bodies.val[id.val]? = some b)
    (level : refs.scopes.levels.val[id.val]? = some l) (a : Answers s g refs m)
    (h : ClosedReading g refs m s.system id b l xs)
    (slots : Safe g s.system) (funds : Funded m s.gates clock) :
    ∃ z after, signature.equations.Selection.references s g refs.scopes refs.facts refs.map id clock =
        .ok (z,after) ∧ Logged g refs m s id xs z ∧ Funded m z.gates after := by
  obtain ⟨out,rows,path⟩ := h.rows
  obtain ⟨t,v,gates,spent,run,ok,order,remaining⟩ := readings path level stored rows a funds slots h.small
    (o := alloc.vec.Vec.new _) (by simpa using h.space)
  have lev : scope.Scopes.level refs.scopes id = .ok l := by simp [scope.Scopes.level,fetch,level]
  have first := Equations.rows lev 0#usize (by simp) run
  have noneAt : signature.System.key t id = .ok none := by
    obtain ⟨sig,read,closedAt⟩ := h.head
    rw [ok.stable,← closedAt]
    exact key_read read
  have bound : id.val < t.rows.val.length := by rw [ok.stable]; exact h.inside
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice (Vec graph.Node)) t.rows.slice id =
      .ok (t.rows.val[id.val]?,t.rows.slice.set_opt id) := RustM3.update _ _
  let z := {s with system := {t with rows := RustM3.write t.rows id v}, gates := gates}
  refine ⟨z,spent,?_,⟨?_,v,by simpa using order,?_,?_,?_⟩,remaining⟩
  · simp [signature.equations.Selection.references,signature.equations.projected,
      (Admit.body_iff ..).mpr stored,h.body,first,noneAt,lift,alloc.vec.Vec.deref_mut,edit,
      List.getElem?_eq_getElem bound,z,RustM3.write]
  · change Weave g refs m s.system xs {s.system with uses := t.uses}
    rwa [← ok.stable]
  · simp [z,RustM3.write_val,bound]
  · unfold z
    rw [ok.stable]
  · change (RustM3.write t.rows id v).val = _
    rw [RustM3.write_val,ok.stable]

/-- Replacing a recorded row cannot change a callee, a conditional guard,
a signature or the supply test. -/
private theorem afterRow {z : signature.Selection} (a : Answers s g refs m)
    (log : Logged g refs m s id xs z) (start : Safe g s.system) (small : Small xs) :
    Answers z g refs m ∧ Safe g z.system ∧ z.system.order = s.system.order ∧
    ∀ j, ToClose g refs m s j → ToClose g refs m z j := by
  obtain ⟨weave,v,_,_,eq,list⟩ := log
  have size := congrArg List.length list
  rw [List.length_set] at size
  have safe := weave.preserves start small
  rw [eq]
  refine ⟨?_,?_,rfl,?_⟩
  · obtain ⟨tables,spell,inj,h⟩ := a
    refine answers tables inj ⟨h.marker,?_,?_⟩
    · exact fun p => (h.head p).resetRecords _ _ _
    exact fun p => (h.guard p).resetRecords _ _
  · exact ⟨safe.1,safe.2.1,safe.2.2⟩
  · rintro j ⟨body,atBody,rest⟩
    refine ⟨body,atBody,fun h => ?_⟩
    obtain ⟨level,flag,atLevel,read,active⟩ := rest h
    refine ⟨level,flag,atLevel,read,fun no => ?_⟩
    obtain ⟨ys,ready⟩ := active no
    exact ⟨ys,ready.head,ready.body,ready.rows,ready.space,ready.small,
      show j.val < z.system.rows.val.length by rw [size]; exact ready.inside⟩

private def fields (a : signature.Selection) (w : budget.Meter) :=
  (a.finished, a.system.units, a.system.equations, a.system.earlier, a.system.uses,
    a.system.signatures, a.system.conflicts, a.system.order, a.system.rows, a.plans,
    a.forms, a.bundles, a.gates, a.cycles, a.answers, a.refusals, a.ranges, a.rounds,
    a.classifications, a.interrupted, w)

private theorem scanClosed {i : Usize} {ids : List graph.Instance}
    (order : s.system.order.val.drop i.val = ids)
    (every : ∀ j ∈ ids, ToClose g refs m s j)
    (a : Answers s g refs m) (slots : Safe g s.system) (funds : Funded m s.gates clock) :
    ∃ z w, signature.equations.Selection.close_loop s g refs.scopes refs.facts refs.map clock i =
        .ok (fields z w) ∧ ClosedLog g refs m s ids z ∧ Funded m z.gates w := by
  induction ids generalizing s i clock with
  | nil =>
    have last := List.drop_eq_nil_iff.mp order
    refine ⟨s,clock,?_,.endList,funds⟩
    rw [signature.equations.Selection.close_loop]
    simp [fetch,List.getElem?_eq_none last,fields]
  | cons id ids ih =>
    have here : s.system.order.val[i.val]? = some id := by
      simpa [List.getElem?_drop] using congrArg (fun xs => xs[(0 : Nat)]?) order
    let j := core.num.Usize.saturating_add i 1#usize
    have step : j.val = i.val + 1 := RustM3.add_val i 1#usize (by
      have := (List.getElem?_eq_some_iff.mp here).choose.trans_le s.system.order.property
      simp
      omega)
    have tail : s.system.order.val.drop j.val = ids := by
      simpa [step] using congrArg (fun xs => xs.drop 1) order
    have ready := fun u (h : u ∈ ids) => every u (List.mem_cons_of_mem _ h)
    obtain ⟨b,stored,next⟩ := every id List.mem_cons_self
    have closedAt : signature.equations.closed g id = .ok (closed b.kind) := by
      rw [signature.equations.closed,(Admit.body_iff ..).mpr stored,bind_ok]
      cases b.kind <;> rfl
    rw [signature.equations.Selection.close_loop]
    cases kind : closed b.kind with
    | false =>
      obtain ⟨z,w,run,log,paid⟩ := ih tail ready a slots funds
      refine ⟨z,w,?_,.skip stored (.inl kind) log,paid⟩
      simp [fetch,here,closedAt,kind,lift]
      exact run
    | true =>
      obtain ⟨l,flag,level,refused,active⟩ := next kind
      have lev : scope.Scopes.level refs.scopes id = .ok l := by simp [scope.Scopes.level,fetch,level]
      cases flag with
      | true =>
        obtain ⟨z,w,run,log,paid⟩ := ih tail ready a slots funds
        refine ⟨z,w,?_,.skip stored (.inr ⟨l,level,refused⟩) log,paid⟩
        simp [fetch,here,closedAt,kind,lev,Lifting.refusal_range,refused,lift]
        exact run
      | false =>
        obtain ⟨xs,h⟩ := active rfl
        obtain ⟨t,c,call,one,cost⟩ := closed_reader stored level a h slots funds
        obtain ⟨keep,safe,same,more⟩ := afterRow a one slots h.small
        obtain ⟨z,w,run,log,paid⟩ := ih (s := t) (i := j) (by rwa [same])
          (fun u mem => more _ (ready u mem)) keep safe cost
        refine ⟨z,w,?_,.visit stored kind level refused h one log,paid⟩
        obtain ⟨_,reserve⟩ := funds
        simp [fetch,here,closedAt,kind,lev,Lifting.refusal_range,refused,core.option.Option.is_none,reserve.clear,call,lift]
        exact run

/-- On the selected order, every live written body and every live branch
runs the same reference walker, including when it contributes no equation. -/
theorem close_run (every : ∀ j ∈ s.system.order.val, ToClose g refs m s j)
    (a : Answers s g refs m) (slots : Safe g s.system) (funds : Funded m s.gates clock) :
    ∃ z w, signature.equations.Selection.close s g refs.scopes refs.facts refs.map clock =
        .ok (z,w) ∧ ClosedLog g refs m s s.system.order.val z ∧ Funded m z.gates w := by
  obtain ⟨z,w,run,log,paid⟩ := scanClosed (i := 0#usize) (by simp) every a slots funds
  refine ⟨z,w,?_,log,paid⟩
  rw [signature.equations.Selection.close,run,bind_ok]
  rfl

end RustM4.Roles
