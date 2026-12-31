import Proofs.M4.SourceChoosingWorld

/-! The questions about one written name or path. They read the settled
facts of its source expression and return stored addresses. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {r : signature.roles.References} {R : graph.Node → Prop}

theorem World.low {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} (w : World g s f t R)
    (n : graph.Node) (h : R n) : n.val < g.nodes.val.length := (w.sources.walk n h).low

/-- Follow a run that calls only proved functions, and close the facts about
stored addresses that stepping leaves over. -/
scoped macro "walks" : tactic => `(tactic| (step*; all_goals (first | assumption | (simp_all; done) | grind)))

/-- A flag that a match computes without a call. -/
scoped macro "flag" : tactic => `(tactic|
  refine via (fun _ => True) (by (repeat' split) <;> exact returns rfl trivial) (fun _ _ => ?_))

/-- Follow a run whose flags are computed by matches. -/
scoped macro "flows" : tactic => `(tactic|
  (step*; all_goals (try flag); all_goals (try step*); all_goals (try flag); all_goals (try step*);
   all_goals (try flag); all_goals (try step*);
   all_goals (first | assumption | (simp_all; done) | grind)))

theorem member_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : Kept g r.map R n) :
    signature.roles.References.member r g n ⦃ o => ∀ m, o = some m → m.val < g.members.val.length ⦄ := by
  have low := w.low
  have here := h.1
  unfold signature.roles.References.member
  walks

attribute [scoped step] member_ref

theorem invocation_ref (w : World g r.scopes r.facts r.map R) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) :
    signature.roles.invocation r.facts i ⦃ o => ∀ j, o = some j → j.val < g.bodies.val.length ⦄ := by
  unfold signature.roles.invocation
  walks

attribute [scoped step] invocation_ref

theorem callable_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : Kept g r.map R n) :
    signature.roles.References.callable r g n ⦃ o => ∀ j, o = some j → j.val < g.bodies.val.length ⦄ := by
  have low := w.low
  have here := h.1
  unfold signature.roles.References.callable
  walks

theorem first_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : Kept g r.map R n) :
    signature.roles.References.first r g n ⦃ o => ∀ j, o = some j → j.val < g.bodies.val.length ⦄ := by
  have low := w.low
  have here := h.1
  unfold signature.roles.References.first
  walks

theorem route_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : Kept g r.map R n) :
    signature.roles.References.route r n ⦃ v => ∀ m, v = .Declared m → m.val < g.members.val.length ⦄ := by
  have low := w.low
  have here := h.1
  unfold signature.roles.References.route
  walks

theorem redeclared_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : R n) :
    signature.roles.References.redeclared r g n ⦃ o =>
      (∀ i, o = some (.Known i) → i.val < g.bodies.val.length) ∧
      (∀ i, o = some (.Runtime (some i)) → i.val < g.bodies.val.length) ⦄ := by
  have low := w.low
  unfold signature.roles.References.redeclared
  walks

theorem callee_structure_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : R n) :
    «structure».order.Facts.callee_structure r.facts g n ⦃ o =>
      (∀ i, o = .Known i → i.val < g.bodies.val.length) ∧
      (∀ i, o = .Runtime (some i) → i.val < g.bodies.val.length) ⦄ := by
  have low := w.low
  unfold «structure».order.Facts.callee_structure
  step as ⟨e,read⟩
  cases term : e.term
  case Dot _ _ _ o _ => cases o <;> walks
  all_goals walks

attribute [scoped step] callable_ref first_ref route_ref redeclared_ref callee_structure_ref

theorem structure_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : R n) :
    signature.roles.References.structure r g n ⦃ o =>
      (∀ i, o = .Known i → i.val < g.bodies.val.length) ∧
      (∀ i, o = .Runtime (some i) → i.val < g.bodies.val.length) ⦄ := by
  have low := w.low
  unfold signature.roles.References.structure
  walks

attribute [scoped step] structure_ref

theorem declaration_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : R n) :
    signature.roles.References.declaration r g n ⦃ o =>
      ∀ m, o = some m → m.val < g.members.val.length ⦄ := by
  have low := w.low
  unfold signature.roles.References.declaration «structure».order.Facts.declaration
  walks

theorem bare_ref (x : graph.Term) : signature.roles.bare x ⦃ _b => True ⦄ := by
  unfold signature.roles.bare
  walks

attribute [scoped step] declaration_ref bare_ref

theorem marked_call_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : Kept g r.map R n) :
    signature.roles.References.marked_call r g n ⦃ _b => True ⦄ := by
  have low := w.low
  have here := h.1
  unfold signature.roles.References.marked_call
  walks

theorem invoked_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : R n) :
    «structure».order.Facts.invoked r.facts g n ⦃ o => ∀ m, o = some m → R m ⦄ := by
  have low := w.low
  have call := w.sources.call
  have dot := w.sources.dot
  unfold «structure».order.Facts.invoked
  step
  step
  split
  case h_12 =>
    step
    step as ⟨e1,read1⟩
    cases term : e1.term
    case Dot _ _ _ o _ => cases o <;> walks
    all_goals walks
  all_goals walks

attribute [scoped step] marked_call_ref invoked_ref

theorem marker_of_ref (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : Kept g r.map R n) :
    signature.roles.References.marker_of r g n ⦃ o =>
      ∀ m, o = some m → m.val < g.members.val.length ⦄ := by
  have low := w.low
  have here := h.1
  unfold signature.roles.References.marker_of
  walks

attribute [scoped step] marker_of_ref

theorem slots_ref (w : World g r.scopes r.facts r.map R) {o : Option graph.Instance}
    (low : ∀ i, o = some i → i.val < g.bodies.val.length) :
    signature.roles.slots g o ⦃ _k => True ⦄ := by
  unfold signature.roles.slots
  walks

theorem row_role_ref (w : World g r.scopes r.facts r.map R) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) {n : graph.Node} (h : Kept g r.map R n) :
    signature.roles.References.row_role r g i n ⦃ v => ∀ k, v ≠ .Guarded k ⦄ := by
  have low := w.low
  have here := h.1
  unfold signature.roles.References.row_role
  walks

attribute [scoped step] slots_ref row_role_ref

end RustM4.Configured.SourceChoosing
