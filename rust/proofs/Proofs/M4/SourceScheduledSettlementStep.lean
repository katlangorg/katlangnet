import Proofs.M4.SourceScheduledSettlementDetect
import Proofs.M4.SourceScheduledSettlementDirect
import Proofs.M4.SourceScheduledSettlementEndpoint
import Proofs.M4.SourceScheduledSettlementProviders

/-! One visit of the solver runs the same passes over the raw, the lower and
the formation layer, and detects inputs in the last one. The changes travel
through all three layers, so the room for them is fixed before the first. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap m top : Nat} {i : graph.Instance}

/-- The waits and answers that the passes over one layer can record. -/
def toll (g : graph.Graph) (s : scope.Scopes) (d : Nat) (i : graph.Instance) : Nat :=
  span s i*(d+2) + targets g i + 5

/-- A layer whose tables leave room for all answers of one step. -/
structure Roomy (g : graph.Graph) (cap m : Nat) (f : «structure».Facts) : Prop where
  held : Held g f
  saved : f.offers.answers.entries.val.length + cap ≤ Usize.max
  offered : f.offers.provided.entries.val.length ≤ m

/-- The tables of one layer after a visit that kept `n` answers. -/
structure Grown (g : graph.Graph) (top n : Nat) (f u : «structure».Facts) : Prop where
  held : Held g u
  answers : u.offers.answers.entries.val.length ≤ f.offers.answers.entries.val.length + n
  offered : u.offers.provided.entries.val.length ≤ top

/-- The changes move on to the next layer, which starts its own account. -/
theorem Fuel.shift {u : «structure».Facts} {n : Nat} (h : Fuel g past cap top f c k)
    (r : Roomy g cap m u) (size : u.offers.answers.entries.val.length ≤ n) :
    Fuel g (n,c.kept.val) cap m u c k := by
  have := h.carried
  have := r.saved
  exact ⟨h.waits,h.low,by omega,h.carried,h.found,r.offered,size.trans (Nat.le_add_right ..),
    le_rfl⟩

theorem Roomy.move {u : «structure».Facts} (r : Roomy g cap m f) (held : Held g u)
    (same : u.offers = f.offers) : Roomy g cap m u :=
  ⟨held,by rw [same]; exact r.saved,by rw [same]; exact r.offered⟩

/-- No flag of a summary names a handle. -/
theorem Summed.flags {x : «structure».Summary} (h : Summed g x) (a b : Bool)
    (e : «structure».Gate) : Summed g {x with complete := a, has_input := b, guard := e} :=
  ⟨h.row,h.link,h.endpoint,h.surface,h.direct,h.target,h.wait,h.providers,h.inputs⟩

/-- One visit returns and keeps every layer sound. The count of kept answers
bounds the growth of every table of answers, and detection notes at most one
name in each table for every recorded expression of the visited body. -/
theorem step_runs (q : Ground g s d) (w : Weighed g s) {l : «structure».solve.Layers}
    (raw : Roomy g cap m l.raw) (lower : Roomy g cap m l.lower) (formation : Roomy g cap m f)
    (inside : i.val < g.bodies.val.length) (listed : i ∈ s.order.val)
    (wide : m + targets g i ≤ top) (small : top ≤ Usize.max)
    (one : s.inferred.entries.val.length + span s i ≤ Usize.max)
    (two : s.excluded.entries.val.length + span s i ≤ Usize.max)
    (waits : c.dependencies.val.length + 3*toll g s d i ≤ Usize.max)
    (low : ∀ d ∈ c.dependencies.val, d.val < g.bodies.val.length)
    (carried : c.answers.val.length + 3*toll g s d i ≤ cap)
    (found : ∀ a ∈ c.answers.val, Lent g a.found) :
    «structure».solve.Layers.step l g s f i c ⦃ v t e z =>
      Grown g top z.kept.val l.raw v.raw ∧ Grown g top z.kept.val l.lower v.lower ∧
      Grown g top z.kept.val f e ∧ (∀ d ∈ z.dependencies.val, d.val < g.bodies.val.length) ∧
      Noted s t (span s i) ⦄ := by
  unfold toll at waits carried
  unfold «structure».solve.Layers.step
  step with summary_runs formation.held inside as ⟨own,_,_⟩
  step with edit_runs raw.held inside as ⟨x,back,_,sum,write⟩
  obtain ⟨held,same⟩ := write _ (sum.flags own.complete x.has_input x.guard)
  have raw' := raw.move held same
  step with edit_runs held inside as ⟨x1,back1,_,sum1,write1⟩
  step with edit_runs lower.held inside as ⟨x2,back2,_,sum2,write2⟩
  obtain ⟨held2,same2⟩ := write2 _ (sum2.flags own.complete x2.has_input x2.guard)
  have lower' := lower.move held2 same2
  step with edit_runs held2 inside as ⟨x3,back3,_,sum3,write3⟩
  obtain ⟨held1,same1⟩ := write1 _ (sum1.flags x1.complete own.has_input x1.guard)
  have raw'' := raw'.move held1 same1
  have room := raw''.saved
  have start : Kept g (l.raw.offers.answers.entries.val.length,c.kept.val) cap m
      ((2*(span s i*(d+2) + targets g i + 5) + 5 + targets g i) + span s i*(d+2))
      (back1 {x1 with has_input := own.has_input}) c :=
    ⟨held1,⟨by omega,low,by omega,by omega,found,raw''.offered,
      by rw [same1,same]; exact Nat.le_add_right ..,le_rfl⟩⟩
  step with project_runs q inside start as ⟨f3,c1,k1⟩
  step with providers_runs q inside listed
    (k1.weaken (j := (2*(span s i*(d+2) + targets g i + 5) + 5) + targets g i) (by omega))
    wide small as ⟨f4,c2,k2⟩
  step with transport_runs q
    (k2.weaken (j := (2*(span s i*(d+2) + targets g i + 5) + 2) + 3) (by omega)) inside false
    as ⟨f5,c3,k3⟩
  step with direct_runs q k3 inside as ⟨f6,c4,k4⟩
  step with summary_runs k4.1 inside as ⟨x4,_,_⟩
  step with restriction_runs as ⟨g1⟩
  obtain ⟨held3,same3⟩ := write3 _ (sum3.flags x3.complete own.has_input x3.guard)
  have lower'' := lower'.move held3 same3
  step with edit_runs held3 inside as ⟨x5,back5,_,sum5,write5⟩
  obtain ⟨held5,same5⟩ := write5 _ (sum5.flags x5.complete x5.has_input g1)
  have second : Kept g (l.lower.offers.answers.entries.val.length,c4.kept.val) cap m
      ((span s i*(d+2) + targets g i + 5 + 5 + targets g i) + span s i*(d+2))
      (back5 {x5 with guard := g1}) c4 :=
    ⟨held5,(k4.2.shift (lower''.move held5 same5) (by rw [same5,same3,same2])).weaken (by omega)⟩
  step with project_runs q inside second as ⟨f9,c5,k5⟩
  step with providers_runs q inside listed
    (k5.weaken (j := (span s i*(d+2) + targets g i + 5 + 5) + targets g i) (by omega))
    wide small as ⟨f10,c6,k6⟩
  step with transport_runs q
    (k6.weaken (j := (span s i*(d+2) + targets g i + 5 + 2) + 3) (by omega)) inside false
    as ⟨f11,c7,k7⟩
  step with direct_runs q k7 inside as ⟨f12,c8,k8⟩
  step with summary_runs k8.1 inside as ⟨x6,_,_⟩
  step with restriction_runs as ⟨g2⟩
  step with edit_runs formation.held inside as ⟨x7,back7,_,sum7,write7⟩
  obtain ⟨held7,same7⟩ := write7 _ (sum7.flags x7.complete x7.has_input g2)
  have third : Kept g (f.offers.answers.entries.val.length,c8.kept.val) cap m
      ((5 + targets g i) + span s i*(d+2)) (back7 {x7 with guard := g2}) c8 :=
    ⟨held7,(k8.2.shift (formation.move held7 same7) (by rw [same7])).weaken (by omega)⟩
  step with project_runs q inside third as ⟨e1,c9,k9⟩
  step with providers_runs q inside listed k9 wide small as ⟨e2,c10,k10⟩
  step with detect_runs q w k10 inside one two as ⟨e3,t,c11,k11,noted⟩
  step with transport_runs q (k11.weaken (j := 2+3) (by omega)) inside true as ⟨e4,c12,k12⟩
  step with direct_runs (q.noted noted) (k12.weaken (j := 0+2) (by omega)) inside as ⟨e5,c13,k13⟩
  have one' := k4.2.account
  have two' := k8.2.account
  have more : c4.kept.val ≤ c8.kept.val := k8.2.grown
  have last : c8.kept.val ≤ c13.kept.val := k13.2.grown
  exact ⟨⟨k4.1,by dsimp only at one' ⊢; omega,k4.2.offered⟩,
    ⟨k8.1,by dsimp only at two' ⊢; omega,k8.2.offered⟩,⟨k13.1,k13.2.account,k13.2.offered⟩,
    k13.2.low,noted⟩

end RustM4.Configured.SourceScheduledSettlement
