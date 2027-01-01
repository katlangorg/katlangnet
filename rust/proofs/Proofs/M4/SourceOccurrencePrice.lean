import Proofs.M4.SourceGraphBounds
import Proofs.M4.HostMeter

/-! Follow a completed occurrence to the single allocation charged
after the last spread. Forwarding and argument formation can have
already stopped the meter. Keep that earlier result. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2

variable {g h : graph.Graph} {m u : overlay.Map} {id : graph.Instance}
  {n : graph.Node} {s : scope.Scopes} {sel : signature.Selection}
  {a z : rewrite.Rewrites} {b t : budget.Meter}

def extent (g : graph.Graph) : Nat := g.nodes.val.length + g.rows.val.length

def measure (g : graph.Graph) : Usize :=
  core.num.Usize.saturating_add (alloc.vec.Vec.len g.nodes) (alloc.vec.Vec.len g.rows)

theorem source_records (room : extent g ≤ Usize.max) :
    rewrite.records g = .ok (measure g) ∧ (measure g).val = extent g := by
  refine ⟨rfl,?_⟩
  unfold measure
  rw [RustM3.add_val _ _ (by simpa [extent] using room)]
  simp [extent]

/-- These are the two operations that can contribute to the meter
between measuring the original graph and charging the new entries. -/
def During (a : rewrite.Rewrites) (g : graph.Graph) (s : scope.Scopes)
    (sel : signature.Selection) (id : graph.Instance) (n : graph.Node)
    (b before : budget.Meter) : Prop :=
  ∃ map out r arena next clock h u d v k w,
    rewrite.forward.Rewrites.forward a g map s sel (id,n) b =
      .ok (out,r,arena,next,clock) ∧
    rewrite.Rewrites.demanded r h u s sel (id,n) clock = .ok (d,v,k,w,before)

/-- All returned paths pay on the final graph, even when a new call
or spread was installed after child reconstruction. -/
theorem source_occurrence_request
    (run : rewrite.Rewrites.occurrence a g m s sel (id,n) b = .ok (z,h,u,t)) :
    ∃ before flag, During a g s sel id n b before ∧
      budget.Meter.allocate before (core.num.Usize.saturating_sub (measure h) (measure g)) =
        .ok (flag,t) := by
  unfold rewrite.Rewrites.occurrence at run
  simp only [rewrite.records,bind_ok,uncurry_apply_pair] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨map,certain⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨out,r,arena,next,clock⟩,forward,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨p,_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨map',_,run⟩ := returned run
  obtain ⟨⟨d,v,k,w,before⟩,demand,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_,_,run⟩ := returned run
  simp only [lift,bind_ok] at run
  obtain ⟨⟨flag,_⟩,charge,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  cases Result.ok_injective run
  exact ⟨before,flag,⟨map,out,r,arena,next,clock,p,map',d,v,k,w,forward,demand⟩,charge⟩

theorem source_occurrence_charge
    (run : rewrite.Rewrites.occurrence a g m s sel (id,n) b = .ok (z,h,u,t))
    (space : extent h ≤ Usize.max) (growth : extent g ≤ extent h) :
    ∃ before flag amount, During a g s sel id n b before ∧
      budget.Meter.allocate before amount = .ok (flag,t) ∧
      amount.val = extent h - extent g ∧
      (flag = true ↔ t.failure = none) ∧
      (t.failure = none → t.storage.val = before.storage.val + (extent h - extent g)) ∧
      (before.failure ≠ none → t.failure = before.failure) ∧
      (extent h = extent g → t = before) := by
  obtain ⟨before,flag,steps,charge⟩ := source_occurrence_request run
  let amount := core.num.Usize.saturating_sub (measure h) (measure g)
  have size : amount.val = extent h - extent g := by
    unfold amount
    rw [RustM3.sub_val,(source_records space).2,
      (source_records (growth.trans space)).2]
  obtain ⟨_,_,call,adv,iff,done⟩ := HostRules.allocated before amount
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans charge))
  refine ⟨before,_,amount,steps,charge,size,iff,fun clear => ?_,adv.sticky,?_⟩
  · rw [← size]
    exact done (iff.mpr clear)
  intro same
  have zero : amount = 0#usize := UScalar.eq_of_val_eq (by rw [size,same,Nat.sub_self]; rfl)
  change budget.Meter.allocate before amount = _ at charge
  rw [zero] at charge
  have sameStorage : core.num.Usize.saturating_add before.storage 0#usize = before.storage := by
    apply UScalar.eq_of_val_eq
    rw [RustM3.add_val _ _ (by
      simp [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt before.storage.hBounds)]
    simp
  simp [budget.Meter.allocate,lift,sameStorage] at charge
  exact charge.2.symm

/-- Exhaustion leaves the stored count unchanged. Preserve the first
failure when the forwarding or argument pass already stopped. -/
theorem source_storage_stop {amount : Usize} {flag : Bool}
    (call : budget.Meter.allocate b amount = .ok (flag,t))
    (over : b.max_storage.val - b.storage.val < amount.val) :
    flag = false ∧ t.storage = b.storage ∧
      t.failure = some (b.failure.getD (.Storage b.max_storage)) := by
  cases fail : b.failure <;>
    simp [budget.Meter.allocate,lift,RustM3.sub_val,over,budget.Meter.stop,fail,
      core.option.Option.is_none] at call
  all_goals
    obtain ⟨rfl,rfl⟩ := call
    simp [fail]

end RustM4.Configured.SourceGraphRoom
