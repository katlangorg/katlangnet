import Proofs.M4.SourceScheduledReadingsWalks

/-! One output row with a single Boolean and no work left. The first visit
records a work refusal, so the former statement that a row leaves the
whole path state unchanged fails. The state satisfies every other premise
of that statement. It is an input of the internal operation, not a
submitted source. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored rowed
open exposure.checks (Task Denied Walk)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : Walk} {P m k l q h u n b d e c : Nat}
  {id site owner : graph.Instance} {w : walk.Pending Task}

/-- The former statement, before a new row paid for its items. -/
def FormerRowStatement : Prop := ∀ {g : graph.Graph} {x : Walk} {P m k l h u n b d e : Nat}
    {site : graph.Instance} (_ : m ≤ Usize.max) (_ : Room g m k h (u+l) x.work)
    (_ : Going g P n (b+1) d e x) (_ : site.val < g.bodies.val.length) {row : graph.Rows}
    (_ : row.val < g.rows.val.length) (_ : Narrow g l)
    (_ : ∀ v, g.rows.val[row.val]? = some v → ∀ n ∈ v.val, Nested g h (.inr n)),
    Walk.rows x g site row ⦃ y => Room g m k h u y.work ∧ Going g P n b d e y ∧
      y.paths = x.paths ⦄

theorem one_row_refutes : ¬ FormerRowStatement := by
  intro claimed
  have large := RustM2.room
  let a : graph.Algorithm :=
    ⟨0#usize,0#usize,none,false,none,.Written,false,0#usize,0#usize,
      alloc.vec.Vec.new _,0#usize,alloc.vec.Vec.new _,none⟩
  let node : graph.Expression := ⟨.Boolean true,none,none⟩
  obtain ⟨ns,_,nodes⟩ := RustM2.push (alloc.vec.Vec.new _) node (by simp; omega)
  obtain ⟨items,_,item⟩ := RustM2.push (alloc.vec.Vec.new graph.Node) 0#usize (by simp; omega)
  obtain ⟨rs,_,rows⟩ := RustM2.push (alloc.vec.Vec.new _) items (by simp; omega)
  obtain ⟨bs,_,bodies⟩ := RustM2.push (alloc.vec.Vec.new _) a (by simp; omega)
  let g : graph.Graph := ⟨alloc.vec.Vec.new _,0#usize,⟨RustM3.Names.blank,alloc.vec.Vec.new _⟩,
    ns,rs,alloc.vec.Vec.new _,alloc.vec.Vec.new _,bs,alloc.vec.Vec.new _⟩
  have count : g.bodies.val.length = 1 := by simp [g,bodies]
  have low : (0#usize : Usize).val < g.bodies.val.length := by simp [count]
  have inside : (0#usize : Usize).val < g.rows.val.length := by simp [g,rows]
  have narrow : Narrow g 1 := by
    refine ⟨?_,?_,?_⟩
    · simp [g,rows,item]
    · simp [g]
    · simp [g,bodies,a]
  have row : g.rows.val[(0#usize).val]? = some items := by simp [g,rows]
  have nested : Nested g 1 (.inr 0#usize) := by
    refine .node (b := node) (xs := []) (by simp [g,nodes]) rfl (by simp) ?_
    intro i bad
    cases bad
  have each : ∀ v, g.rows.val[(0#usize).val]? = some v → ∀ n ∈ v.val, Nested g 1 (.inr n) := by
    intro v read n mem
    cases Option.some.inj (row.symm.trans read)
    simp [item] at mem
    rw [mem]
    exact nested
  obtain ⟨u,new,ok,nil,empty⟩ := Ownership.empty Unit
  obtain ⟨_,made,kept,_,sum⟩ := finishes (kept_new Unit 1 1)
  cases Result.ok_injective (new.symm.trans made)
  obtain ⟨keys,_,known,zero,_⟩ := finishes (kept_new Usize 1 3)
  obtain ⟨pieces,_,ready,_⟩ := Ownership.empty exposure.clause.Piece
  let clock : budget.Meter :=
    ⟨0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,none,none⟩
  let paths : exposure.crossing.Crossings :=
    ⟨clock,⟨alloc.vec.Vec.new _,pieces,true⟩,0#usize,alloc.vec.Vec.new _,keys,u⟩
  let x : Walk := ⟨⟨alloc.vec.Vec.new _,0#usize⟩,u,u,u,keys,alloc.vec.Vec.new _,paths⟩
  have left : owed u (fun i _ => 1 + brood g i) 1 1 = 1 := by
    rw [sum,Finset.sum_product]
    simp [brood,g,bodies,a]
  have fee := known.full
  rw [zero] at fee
  have calm : Calm g 3 0 paths := by
    refine ⟨by rw [count]; exact known,?_,?_,?_,ready,.inl rfl⟩
    · simp [paths,zero]
    · rw [count]
      simpa [paths] using fee.le
    · simp [paths]
  have going : Going g 3 0 (0+1) 0 0 x := by
    refine ⟨?_,⟨ok,?_⟩,⟨ok,?_⟩,known.aligned,?_,?_,calm⟩
    · rw [count]; exact kept
    · simp [x,nil]
    · simp only [x,count,nil,left,List.length_nil]; omega
    · simp [x]
    · simp [x]
  have first : Room g 1 0 1 (0+1) x.work :=
    ⟨0,heap_new _ _,le_rfl⟩
  obtain ⟨y,run,_,_,same⟩ := finishes
    (claimed (by omega) first going low inside narrow each)
  obtain ⟨fresh,t,put,_,iffFresh,_⟩ :=
    Ownership.insert ok 0#usize 0#usize () (by rw [nil]; simp; omega)
  have inserted : fresh = true := iffFresh.mpr (by
    rintro ⟨y,hit⟩
    have := (empty _ _ y).mpr hit
    cases this)
  subst fresh
  obtain ⟨xs,get,v,read,list⟩ := finishes (bundle_runs (g := g) (i := 0#usize) inside)
  cases Option.some.inj (row.symm.trans read)
  have full : Slice.len xs > core.num.Usize.saturating_sub clock.max_work clock.work := by
    simp [clock,UScalar.lt_equiv,RustM3.sub_val,list,item]
  let stopped := {clock with failure := some (budget.Stop.Work 0#usize)}
  have spent : budget.Meter.spend clock (Slice.len xs) = .ok (false,stopped) := by
    simp only [budget.Meter.spend,lift,bind_ok,ite_eq_left full]
    simp [clock,stopped,budget.Meter.stop,core.option.Option.is_none]
  unfold Walk.rows at run
  change scope.Index.insert x.bundles 0#usize 0#usize () = .ok (true,t) at put
  change budget.Meter.spend x.paths.clock (Slice.len xs) = .ok (false,stopped) at spent
  rw [put,bind_ok] at run
  simp only [uncurry_apply_pair,↓reduceIte,get,bind_ok,spent,Bool.false_eq_true] at run
  cases Result.ok_injective run
  have bad := congrArg (fun q : exposure.crossing.Crossings => q.clock.failure) same
  cases bad

end RustM4.Configured.SourceScheduledReadings
