import Proofs.M4.SourceScheduledChecksGrow
import Proofs.M4.SourceScheduledChecksSaved
import Proofs.M4.ChildOrder

/-! One written level, no work left and one edge. The edge records a work
refusal, so the former statement that it leaves the clock unchanged
fails. The state satisfies every other premise of that statement. It is
an input of the internal operation, not a submitted source. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access
open SourceScheduledSettlement (returns finishes via push_runs pop_runs)

variable {g : graph.Graph} {s : scope.Scopes} {paths : Site} {f t u : Access.Flow} {c n k : Nat}

private theorem Grows.first (h : Flowing g s paths f) (blank : Unused f) (fresh : Blank g f) :
    Grows g s paths (left f.clock) f (4 * g.bodies.val.length + due f.clock) :=
  {h with
    shared := blank.fresh
    known := by simp [Entry,blank.initialized]
    joint := blank.joins
    low := ⟨4 * g.bodies.val.length,⟨fresh.1.le,fun p hit => by simp [fresh.2 p hit],
      by simp [blank.rows],by simp [blank.initialized],by simp [blank.unjoined],
      by simp [blank.tests]⟩,le_rfl⟩
    cap := le_rfl}

/-- The former statement, before an edge paid for itself. -/
def FormerEdgeStatement : Prop := ∀ {g : graph.Graph} {s : scope.Scopes} {paths : Site}
    {f : Access.Flow} {c n : Nat} (_ : Grows g s paths c f n) (_ : n < Usize.max) {i j : Slot}
    (_ : i.val < f.sets.val.length) (_ : j.val < f.sets.val.length),
    exposure.Flow.edge f i j ⦃ t => After g s paths c f (n+1) t ∧
      t.sets.val.length = f.sets.val.length ∧ t.clock = f.clock ⦄

theorem one_edge_refutes : ¬ FormerEdgeStatement := by
  intro claimed
  have large := RustM2.room
  let a : graph.Algorithm :=
    ⟨0#usize,0#usize,none,false,none,.Written,false,0#usize,0#usize,
      alloc.vec.Vec.new _,0#usize,alloc.vec.Vec.new _,none⟩
  let level : scope.Level :=
    ⟨0#usize,false,false,false,false,false,none,none,0#usize,
      alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize⟩
  obtain ⟨bs,_,bodies⟩ := RustM2.push (alloc.vec.Vec.new _) a (by simp; omega)
  obtain ⟨ls,_,levels⟩ := RustM2.push (alloc.vec.Vec.new _) level (by simp; omega)
  let g : graph.Graph := ⟨alloc.vec.Vec.new _,0#usize,⟨RustM3.Names.blank,alloc.vec.Vec.new _⟩,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,bs,
    alloc.vec.Vec.new _⟩
  obtain ⟨ps,_,_,_,_⟩ := Ownership.empty graph.Member
  obtain ⟨cap,_,_,_,_⟩ := Ownership.empty scope.Binding
  obtain ⟨x,_,_,_,_⟩ := Ownership.empty Unit
  let s : scope.Scopes := ⟨ls,alloc.vec.Vec.new _,0#usize,0#usize,alloc.vec.Vec.new _,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _,ps,cap,cap,x,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  let clock : budget.Meter :=
    ⟨0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,none,none⟩
  have count : g.bodies.val.length = 1 := by simp [g,bodies]
  have layout : Access.Layout g s := ⟨by simp [s,levels,count],by simp [g]⟩
  have none_here : ∀ (i : Nat) (y : Access.Level), (physical g s)[i]? = some y → y.parent = none := by
    intro i y hit
    have mem := List.mem_of_getElem? hit
    simp [physical,specified,g,s,bodies,levels] at mem
    subst y
    rfl
  have order : Forest (physical g s) := by
    constructor
    · intro i y hit p back
      rw [none_here i y hit] at back
      cases back
    · intro i chain
      cases chain with
      | immediate hit back | further hit back _ =>
        rw [none_here _ _ hit] at back
        cases back
  obtain ⟨f,paths,_,start,flow,unused,blank⟩ :=
    new_runs layout order (by omega) clock
  have early := Grows.first flow unused blank
  have size : (0#usize : Usize).val < f.sets.val.length := by rw [blank.1,count]; simp
  have room : 4 * g.bodies.val.length + due f.clock < Usize.max := by
    simp [start,count,due,left,unread,clock]
    omega
  obtain ⟨t,run,_,_,unchanged⟩ := finishes (claimed early room size size)
  have full : 1#usize > core.num.Usize.saturating_sub clock.max_work clock.work := by
    simp [clock,UScalar.lt_equiv,RustM3.sub_val]
  let stopped := {clock with failure := some (budget.Stop.Work 0#usize)}
  have spent : budget.Meter.spend f.clock 1#usize = .ok (false,stopped) := by
    rw [start]
    simp only [budget.Meter.spend,lift,bind_ok,ite_eq_left full]
    simp [clock,stopped,budget.Meter.stop,core.option.Option.is_none]
  unfold exposure.Flow.edge at run
  rw [spent,bind_ok] at run
  simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
  cases Result.ok_injective run
  have bad := congrArg budget.Meter.failure (unchanged.trans start)
  cases bad

end RustM4.Configured.SourceScheduledChecks
