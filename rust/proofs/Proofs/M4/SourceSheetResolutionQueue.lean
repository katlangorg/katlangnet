import Proofs.M4.SourceSheetResolutionOrdering
import Proofs.M4.SourceSheetResolutionCost

/-! The exact queue entered on a clear settlement. With complete
summaries for its one or two rows, finishing takes the direct path at
every row. No exclusions, publications or deferred recovery intervene
before the final projection. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open katlang_kernel.«structure» katlang_kernel.«structure».solve

structure Swept (o : Opening) where
  s : scope.Scopes
  f : Facts
  layers : Layers
  b : budget.Meter
  clear : b.failure = none
  path : ∃ n first x y charged queue initial raw lower,
    scope.Scopes.fresh o.s.scopes = .ok n ∧
    budget.Meter.record o.s.meter (alloc.vec.Vec.len o.s.scopes.order) = .ok (true,first) ∧
    budget.scale (alloc.vec.Vec.len o.s.scopes.order) 8#usize = .ok x ∧
    budget.scale n 4#usize = .ok y ∧
    budget.Meter.allocate first (core.num.Usize.saturating_add x y) = .ok (true,charged) ∧
    Queue.new o.s.scopes = .ok queue ∧
    Facts.extend o.s.facts o.s.program o.s.scopes = .ok initial ∧
    Facts.extend o.s.deferred.layers.raw o.s.program o.s.scopes = .ok raw ∧
    Facts.extend o.s.deferred.layers.lower o.s.program o.s.scopes = .ok lower ∧
    run_loop0 o.s.program o.s.scopes initial ⟨raw,lower⟩ charged
      (alloc.vec.Vec.len o.s.scopes.order) queue = .ok (s,f,layers,b)

variable {o : Opening} {s : scope.Scopes} {f : Facts}

/-- The only summaries consulted on the direct path. -/
def Ready (q : Swept o) : Prop :=
  ∀ i ∈ q.s.order.val, ∃ a, Facts.summary q.f i = .ok a ∧ a.complete = true

theorem Swept.order (q : Swept o) : q.s.order.val = 0#usize :: (o.c.map fun d => d.prop.body).toList ∧
    q.s.regions.val = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := q.path
  have move : Ownership.Settlement.Updates q.s o.s.scopes :=
    Ownership.Settlement.UpdateTrace.rounds o.s.scopes _ _ _ _ _ _ _ (.refl _) _ last
  rw [unchangedRegions move,(move.tracks (.refl _)).order]
  exact ⟨o.order.1.order,o.start.eager⟩

private theorem next {i j : Usize} (eq : i.val + 1 = j.val) :
    core.num.Usize.saturating_add i 1#usize = j := by
  have b : j.val ≤ Usize.max := by scalar_tac
  apply UScalar.eq_of_val_eq
  rw [RustM3.add_val _ _ (by simp; omega)]
  exact eq

theorem Swept.heads (q : Swept o) (ready : Ready q) :
    finish_loop0 o.s.program q.s q.f true 0#usize =
      .ok (q.s.levels,q.s.order,q.s.earlier,q.s.start,q.s.regions,q.s.unused,q.s.sites,
        q.s.properties,q.s.captures,q.s.inferred,q.s.excluded,q.s.indexed,q.s.module_reads,true) := by
  have shape := q.order.1
  obtain ⟨a,get,yes⟩ := ready 0#usize (by rw [shape]; exact List.mem_cons_self)
  rw [finish_loop0]
  have first := next (i := 0#usize) (j := 1#usize) rfl
  simp only [fetch,deref_val,shape,show (0#usize : Usize).val = 0 from rfl,List.getElem?_cons_zero,
    bind_ok,lift,first,get,yes,↓reduceIte]
  rw [finish_loop0]
  cases eq : o.c with
  | none => simp [fetch,shape,eq]
  | some d =>
    obtain ⟨b,read,done⟩ := ready d.prop.body (by simp [shape,eq])
    have second := next (i := 1#usize) (j := 2#usize) rfl
    simp only [fetch,deref_val,shape,eq,Option.map_some,Option.toList_some,
      show (1#usize : Usize).val = 1 from rfl,List.getElem?_cons_succ,List.getElem?_cons_zero,
      bind_ok,lift,second,read,done,↓reduceIte]
    rw [finish_loop0]
    simp [fetch,shape,eq]

private theorem completed {q : Swept o} {u : scope.Scopes} {h : Facts} {t : budget.Meter}
    (ready : Ready q) (run : finish o.s.program q.s q.f q.b = .ok (u,h,t))
    (clear : t.failure = none) :
    u = q.s ∧ ∃ x, project_final o.s.program q.s q.f q.b = .ok (x,t) ∧ h = {x with settled := true} := by
  have empty : alloc.vec.Vec.is_empty q.s.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,q.order.2]
  rw [finish,q.heads ready,bind_ok] at run
  obtain ⟨⟨x,m⟩,project,run⟩ := returned run
  simp only [uncurry_apply_pair,empty,bind_ok,↓reduceIte] at run
  split at run
  · next bad =>
    cases Result.ok_injective run
    simp [clear] at bad
  cases Result.ok_injective run
  exact ⟨rfl,x,project,rfl⟩

private theorem recorded {m t : budget.Meter} {n} (call : budget.Meter.record m n = .ok (false,t))
    (clear : t.failure = none) : False := by
  rw [budget.Meter.record] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨bad,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  simp [clear] at bad

theorem allocated {m t : budget.Meter} {n} (call : budget.Meter.allocate m n = .ok (false,t))
    (clear : t.failure = none) : False := by
  rw [budget.Meter.allocate] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨bad,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  simp [clear] at bad

private theorem sweep {h : Facts} {k : Layers} {t : budget.Meter}
    (start : Facts.extend o.s.facts o.s.program o.s.scopes = .ok f)
    (run : solve.run o.s.program o.s.scopes f o.s.deferred.layers o.s.meter = .ok (s,h,k,t))
    (clear : t.failure = none) :
    ∃ q : Swept o, finish o.s.program q.s q.f q.b = .ok (s,h,t) := by
  rw [solve.run] at run
  obtain ⟨n,fresh,run⟩ := returned run
  obtain ⟨⟨b,first⟩,debit,run⟩ := returned run
  cases b
  · cases Result.ok_injective run; exact (recorded debit clear).elim
  simp only [lift,bind_ok] at run
  obtain ⟨x,one,run⟩ := returned run
  obtain ⟨y,two,run⟩ := returned run
  obtain ⟨⟨b,charged⟩,pay,run⟩ := returned run
  cases b
  · cases Result.ok_injective run; exact (allocated pay clear).elim
  obtain ⟨queue,new,run⟩ := returned run
  obtain ⟨raw,initial,run⟩ := returned run
  obtain ⟨lower,next,run⟩ := returned run
  obtain ⟨⟨u,v,l,m⟩,loop,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · next ok =>
    obtain ⟨⟨_,_,_⟩,last,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨⟨u,v,k,m,?_,n,first,x,y,charged,queue,f,raw,lower,fresh,debit,one,two,pay,new,start,
      initial,next,loop⟩,last⟩
    simpa using ok
  next bad =>
    cases Result.ok_injective run
    simp [clear] at bad

/-- The state before ordering is the projection of the queue, with
the completion bit set once all rows are complete. -/
theorem Settled.queue (a : Settled o) (clear : a.a.failure = none) :
    ∃ q : Swept o, Ready q → ∃ x,
      project_final o.s.program q.s q.f q.b = .ok (x,a.a) ∧
      order.Facts.order_inputs {x with settled := true} o.s.program q.s = .ok (a.f,a.u) := by
  have run := a.settle
  unfold «structure».settle at run
  obtain ⟨f,start,run⟩ := returned run
  obtain ⟨⟨u,h,k,t⟩,call,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse bad =>
    obtain ⟨_,_,_,same⟩ := (show u = a.u ∧ h = a.f ∧ k = a.layers ∧ t = a.a from by
      simpa only [Prod.mk.injEq] using Result.ok_injective run)
    simp [same,clear] at bad
  obtain ⟨⟨x,v⟩,inputs,run⟩ := returned run
  have before := Ownership.Settlement.UpdateTrace.solved o.s.scopes _ _ _ _ _ (.refl _) _ call
  have later : Ownership.Settlement.Updates v o.s.scopes :=
    Ownership.Settlement.UpdateTrace.order_inputs o.s.scopes _ _ _ before _ inputs
  have empty : alloc.vec.Vec.is_empty v.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,unchangedRegions later,o.start.eager]
  simp only [uncurry_apply_pair,empty,bind_ok,↓reduceIte] at run
  have eq := Result.ok_injective run
  simp only [Prod.mk.injEq] at eq
  obtain ⟨scopeEq,factsEq,_,clock⟩ := eq
  rw [clock] at call
  obtain ⟨q,last⟩ := sweep (o := o) start call clear
  refine ⟨q,fun ready => ?_⟩
  obtain ⟨same,y,project,done⟩ := completed ready last clear
  rw [same,done,scopeEq,factsEq] at inputs
  exact ⟨y,project,inputs⟩

/-- Two local solver questions. First, the entered rows have complete
summaries at the exit of the queue. Second, the final projection of
those rows records the two references in the order-independent table. -/
def Summaries : Prop := ∀ {o : Opening} (q : Swept o), Ready q

def Projection : Prop :=
  ∀ {o : Opening} (a : Settled o) (q : Swept o), Ready q → Share o a.a 2 →
    ∀ x, project_final o.s.program q.s q.f q.b = .ok (x,a.a) → AnswersAt a x

theorem Settled.answered (summaries : Summaries) (project : Projection) (a : Settled o)
    (room : Share o a.a 2) : a.f.settled = true ∧ Answers a := by
  obtain ⟨q,next⟩ := a.queue room.clear
  obtain ⟨x,run,orderAt⟩ := next (summaries q)
  have old := project a q (summaries q) room x run
  obtain ⟨done,keep⟩ := ordered orderAt
  refine ⟨done,?_,?_⟩
  · intro d eq i e n r get call read
    exact keep n _ (old.direct d eq i e n r get call read)
  intro d eq k read found
  exact keep d.item _ (old.formal d eq k read found)

end RustM4.Sheet.SourceSheetResolution
