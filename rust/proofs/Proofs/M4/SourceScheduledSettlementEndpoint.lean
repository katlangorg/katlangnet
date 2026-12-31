import Proofs.M4.SourceScheduledSettlementReads

/-! Choose the endpoint and the surface of one lone row. Each choice reads
stored summaries and records at most one wait. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

theorem restriction_runs (a b : «structure».Endpoint) :
    «structure».solve.restriction a b ⦃ _g => True ⦄ := by
  unfold «structure».solve.restriction
  cases a <;> cases b <;> ends trivial

theorem conditional_runs (h : Held g f) {i : graph.Instance} (inside : i.val < g.bodies.val.length) :
    «structure».queries.Facts.conditional_receiver f g i ⦃ _b => True ⦄ := by
  unfold «structure».queries.Facts.conditional_receiver
  step with summary_runs h inside as ⟨x,_,good⟩
  split
  · ends trivial
  cases row : x.row with
  | none => ends trivial
  | some n =>
    have at_ := good.row n row
    step with expr_runs at_ as ⟨e,_,sound⟩
    cases e.term <;> try ends trivial
    dsimp only
    split
    · step with reference_runs h at_ as ⟨r,_,ref⟩
      cases r.route <;> ends trivial
    · ends trivial

/-- The surface a settled link shows. -/
theorem structural_runs (h : Held g f) {i : graph.Instance} (inside : i.val < g.bodies.val.length)
    (fuel : Fuel g past cap top f c (k+1)) :
    «structure».queries.Facts.structural f g i c ⦃ v z => Spaced g v ∧ Fuel g past cap top f z k ⦄ := by
  have all := fuel.weaken (Nat.le_succ k)
  have seen : ∀ t, t.val < g.bodies.val.length → (do
      let y ← «structure».Facts.summary f t
      «structure».solve.Changes.observe c t y.surface) ⦃ v z => Spaced g v ∧ Fuel g past cap top f z k ⦄ := by
    intro t low
    step with summary_runs h low as ⟨y,_,good⟩
    exact observe_runs fuel low good.surface
  have held : (do
      let b ← «structure».queries.Facts.conditional_receiver f g i
      if b then .ok («structure».Namespace.Runtime (some i),c) else .ok («structure».Namespace.Known i,c))
      ⦃ v z => Spaced g v ∧ Fuel g past cap top f z k ⦄ := by
    step with conditional_runs h inside as ⟨b⟩
    split <;> ends ⟨inside,all⟩
  unfold «structure».queries.Facts.structural
  step with summary_runs h inside as ⟨x,_,good⟩
  have link := good.link
  split
  · cases eq : x.link <;> rw [eq] at link <;> cases x.guard <;>
      branches <;> first | ends ⟨trivial,all⟩ | ends ⟨inside,all⟩
  · cases eq : x.link <;> rw [eq] at link <;> cases x.guard <;>
      branches <;>
      first | exact held | exact seen _ link | ends ⟨trivial,all⟩ | ends ⟨inside,all⟩

theorem naming_runs (q : Ground g s d) (h : Held g f) {n : graph.Node} (at_ : Written g n) :
    «structure».queries.Facts.naming f g n ⦃ _o => True ⦄ := by
  have named : ∀ m : graph.Member, m.val < g.members.val.length →
      «structure».queries.Facts.named_by f g n m ⦃ _o => True ⦄ := by
    intro m low
    unfold «structure».queries.Facts.named_by
    step with property_runs q low as ⟨p,inside⟩
    step with summary_runs h inside as ⟨x⟩
    cases x.naming <;> ends trivial
  unfold «structure».queries.Facts.naming
  step with reference_runs h at_ as ⟨r,_,good⟩
  step with member_of _ good.resolution as ⟨o,low⟩
  cases o with
  | some m => exact named m (low m rfl)
  | none =>
    have route := good.route
    cases eq : r.route <;> rw [eq] at route <;> try ends trivial
    exact named _ route

/-- One endpoint is stored for the row's own body. -/
theorem endpoint_runs (q : Ground g s d) (h : Kept g past cap top k f c) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) {n : graph.Node} (at_ : Written g n)
    {e : «structure».Endpoint} (ok : Ended g e) :
    «structure».queries.Facts.set_endpoint f g i n e ⦃ u => Kept g past cap top k u c ⦄ := by
  unfold «structure».queries.Facts.set_endpoint
  refine via (fun r => Kept g past cap top k r.1 c ∧ r.2 = i) ?_ ?_
  · cases e <;> try ends ⟨h,rfl⟩
    dsimp only
    refine via (fun u => Kept g past cap top k u c) ?_ (fun u kept => by ends ⟨kept,rfl⟩)
    split
    · step with naming_runs q h.1 at_ as ⟨o⟩
      step with edit_runs h.1 inside as ⟨x,back,_,good,put⟩
      obtain ⟨one,same⟩ := put {x with naming := o} {good with}
      ends ⟨one,h.2.move same⟩
    · ends h
  · rintro ⟨u,j⟩ ⟨kept,rfl⟩
    dsimp only at kept ⊢
    step with edit_runs kept.1 inside as ⟨x,back,_,good,put⟩
    obtain ⟨one,same⟩ := put {x with endpoint := e} {good with endpoint := ok}
    ends ⟨one,kept.2.move same⟩

end RustM4.Configured.SourceScheduledSettlement
