import Proofs.M4.SourceGainingBacked

/-! The evidence together with the uses and the meter. Both kinds of evidence
pay from the meter in the uses, so the number of paid entries is its storage.
Every call of a search keeps the two invariants. It never adds to the open
questions without a charge. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- The evidence `e` with the uses `u`. At least `b` is paid. The open
questions and the storage that can still be paid are at most `n` together. -/
structure Ready (g : graph.Graph) (s : scope.Scopes) (z : budget.Meter) (b n : Nat)
    (u : katlang_kernel.«structure».gain.Uses) (e : «structure».gain.Evidence) : Prop where
  uses : Indexed g s z u
  paid : b ≤ u.meter.storage.val
  proof : ∃ ts rs, Backed g u.meter.storage.val e ts rs ∧
    ts.length + (z.max_storage.val - u.meter.storage.val) ≤ n

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {z : budget.Meter}
  {b n : Nat} {u : katlang_kernel.«structure».gain.Uses} {e : «structure».gain.Evidence}

/-- The storage of the evidence stays far below the address space. -/
theorem small (limit : z.max_storage.val ≤ 16777216) : z.max_storage.val + 1328 < Usize.max := by
  have : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  omega

theorem Ready.stands (h : Ready g s z b n u e) : u.meter.storage.val ≤ z.max_storage.val :=
  h.uses.clock.paid

/-- The meter moves on and the evidence stays as it is. -/
theorem Ready.meter (h : Ready g s z b n u e) {m : budget.Meter} (clock : Clocked z m)
    (more : u.meter.storage.val ≤ m.storage.val) : Ready g s z b n {u with meter := m} e := by
  obtain ⟨ts,rs,good,few⟩ := h.proof
  refine ⟨h.uses.meter clock,h.paid.trans more,ts,rs,good.weaken more,?_⟩
  dsimp only
  omega

theorem Ready.spend (h : Ready g s z b n u e) :
    budget.Meter.spend u.meter 1#usize ⦃ r => Ready g s z b n {u with meter := r.2} e ∧
      r.2.storage = u.meter.storage ⦄ := by
  obtain ⟨r,run,clock,same⟩ := finishes h.uses.clock.spend
  exact returns run ⟨h.meter clock (by rw [same]),same⟩

/-- The uses change and keep their meter. -/
theorem Ready.index (h : Ready g s z b n u e) (v : Detector g p s f)
    (few : total occurrences s.levels.val ≤ Usize.max) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) :
    katlang_kernel.«structure».gain.Uses.index u p s f i ⦃ t => Ready g s z b n t e ∧ t.meter = u.meter ⦄ := by
  obtain ⟨t,run,good,same⟩ := finishes (h.uses.index v few low)
  refine returns run ⟨⟨good,?_,?_⟩,same⟩
  · rw [same]
    exact h.paid
  · rw [same]
    exact h.proof

theorem Ready.establish (h : Ready g s z b n u e) (limit : z.max_storage.val ≤ 16777216) (i : Usize) :
    «structure».gain.Evidence.establish e i ⦃ y => Ready g s z b n u y ⦄ := by
  obtain ⟨ts,rs,good,few⟩ := h.proof
  have := small limit
  have := h.stands
  obtain ⟨y,us,run,more,_⟩ := good.establish (by omega) i
  exact returns run ⟨h.uses,h.paid,ts,us,more,few⟩

theorem known_runs (e : «structure».gain.Evidence) (i : Usize) :
    «structure».gain.Evidence.known e i ⦃ _ => True ⦄ := by
  unfold «structure».gain.Evidence.known
  refine via _ (truly (get_runs _ _)) (fun o _ => ?_)
  cases o with
  | none => exact returns rfl trivial
  | some c =>
    dsimp only
    split <;> exact returns rfl trivial

/-- A reason is paid with all its questions. Without the storage for them the
evidence stays as it is. -/
theorem Ready.support (h : Ready g s z b n u e) (limit : z.max_storage.val ≤ 16777216) (i : Usize)
    (needs : Slice «structure».gain.Check) (ok : ∀ c ∈ needs.val, Asked g c) :
    katlang_kernel.«structure».gain.Evidence.support e i needs u.meter
      ⦃ r => Ready g s z b n {u with meter := r.2} r.1 ⦄ := by
  obtain ⟨ts,rs,good,few⟩ := h.proof
  have space := small limit
  have stands := h.stands
  unfold katlang_kernel.«structure».gain.Evidence.support
  simp only [lift,bind_ok]
  refine via _ (h.uses.clock.allocate _) ?_
  rintro ⟨c,m⟩ ⟨clock,more,paid⟩
  simp only [uncurry_apply_pair]
  cases c with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    exact returns rfl (h.meter clock more)
  | true =>
    simp only [↓reduceIte]
    have cost := paid rfl
    have fits := clock.paid
    dsimp only at cost fits more clock
    rw [Structural.saturated] at cost
    have len : (Slice.len needs).val = needs.val.length := by simp
    have unit : (1#usize : Usize).val = 1 := rfl
    rw [len,unit] at cost
    have charge : m.storage.val = u.meter.storage.val + needs.val.length + 1 := by omega
    obtain ⟨y,us,r,run,good1,few1⟩ := good.links (alloc.vec.Vec.len e.reasons) needs.val
      ⟨needs,0⟩ _ _ _ 0#usize (rest_start needs) ok (by omega)
    have iter : core.slice.Slice.iter needs = .ok ⟨needs,0⟩ := rfl
    rw [iter,bind_ok,run,bind_ok]
    have moved : Ready g s z b n {u with meter := m} y := by
      refine ⟨h.uses.meter clock,h.paid.trans more,us,rs,good1.weaken (by dsimp only; omega),?_⟩
      dsimp only
      omega
    have same : («structure».gain.Evidence.mk y.absent y.bound y.rows y.supplied y.claims y.reasons
      y.todo y.ready) = y := rfl
    simp only [uncurry_apply_pair,same]
    split
    · obtain ⟨w,fix,good2⟩ := finishes (moved.establish limit i)
      rw [fix,bind_ok]
      exact returns rfl good2
    · have short := good1.reasons
      obtain ⟨v,push,eq⟩ := RustM2.push y.reasons ⟨i,r⟩ (by omega)
      rw [push,bind_ok]
      refine returns rfl ⟨moved.uses,moved.paid,us,rs,?_,?_⟩
      · have last := good1.weaken (c := m.storage.val) (by omega)
        refine {last with reasons := ?_}
        dsimp only
        rw [eq,List.length_append,List.length_singleton]
        omega
      · dsimp only
        omega

end RustM4.Configured.SourceGaining
