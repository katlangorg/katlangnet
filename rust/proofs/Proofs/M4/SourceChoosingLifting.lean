import Proofs.M4.SourceChoosingTrees

/-! The questions of the role walk about one written use. Each asks at most
once whether a closed list supplies the callee. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {r : signature.roles.References} {R : graph.Node → Prop} {c : signature.Selection}

attribute [scoped step] blocks_runs

theorem peer_runs (h : Good g c) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    signature.roles.Selection.peer c i ⦃ o => ∀ e, o = some e → e.val < c.system.equations.val.length ⦄ := by
  have fit := h.system
  unfold signature.roles.Selection.peer signature.System.current
  step*

attribute [scoped step] peer_runs

theorem early_runs (h : Good g c) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    signature.roles.Selection.early c i ⦃ o => ∀ ps, o = some ps → ps.val < g.patterns.val.length ⦄ := by
  have fit := h.system
  unfold signature.roles.Selection.early
  step*

attribute [scoped step] early_runs

theorem lifts_runs (w : World g r.scopes r.facts r.map R) (q : Lists g) (h : Good g c)
    {n : graph.Node} (kept : Kept g r.map R n) (room : c.gates.entries.val.length < Usize.max)
    (m : budget.Meter) :
    signature.roles.Selection.lifts c g r n m ⦃ _b d u => Good g d ∧ Kin c d ∧ Later m u ∧
      d.gates.entries.val.length ≤ c.gates.entries.val.length + 1 ⦄ := by
  have here := kept.1
  have same := Kin.refl c
  have later := Later.refl m
  unfold signature.roles.Selection.lifts
  step*

attribute [scoped step] lifts_runs

theorem breaks_runs (w : World g r.scopes r.facts r.map R) (q : Lists g) (h : Good g c)
    {n : graph.Node} (kept : Kept g r.map R n) (room : c.gates.entries.val.length < Usize.max)
    (slot : signature.Role) (m : budget.Meter) :
    signature.roles.Selection.breaks_positions c g r n slot m ⦃ _b d u => Good g d ∧ Kin c d ∧
      Later m u ∧ d.gates.entries.val.length ≤ c.gates.entries.val.length + 1 ⦄ := by
  have here := kept.1
  have same := Kin.refl c
  have later := Later.refl m
  unfold signature.roles.Selection.breaks_positions
  flows

attribute [scoped step] breaks_runs

theorem receiver_runs (w : World g r.scopes r.facts r.map R) (q : Lists g) (h : Good g c)
    {n : graph.Node} (kept : Kept g r.map R n) (room : c.gates.entries.val.length < Usize.max)
    (slot : signature.Role) (unsure : Bool) (m : budget.Meter) :
    signature.roles.Selection.receiver_known c g r n slot unsure m ⦃ _b d u => Good g d ∧ Kin c d ∧
      Later m u ∧ d.gates.entries.val.length ≤ c.gates.entries.val.length + 1 ⦄ := by
  have here := kept.1
  have same := Kin.refl c
  have later := Later.refl m
  unfold signature.roles.Selection.receiver_known
  step as ⟨e,read⟩
  refine via (fun p => p.1 = e.term) (by split <;> exact returns rfl (by simp_all)) ?_
  rintro ⟨x,b⟩ rfl
  flows

theorem position_runs (kind : signature.roles.Slots) (i : Usize) (known : Bool) :
    signature.roles.position kind i known ⦃ _b => True ⦄ := by
  unfold signature.roles.position
  step*

theorem arguments_runs (kind : signature.roles.Slots) (o : Option signature.Key) (i : Usize) (known : Bool) :
    signature.roles.arguments kind o i known ⦃ _a => True ⦄ := by
  unfold signature.roles.arguments
  step*

theorem role_runs (b : Bool) (o : Option signature.Key) : signature.roles.role b o ⦃ _r => True ⦄ := by
  unfold signature.roles.role
  step*

attribute [scoped step] rows_low receiver_runs position_runs arguments_runs role_runs

theorem neutral_runs (o : Option signature.Key) : signature.roles.neutral o ⦃ _e => True ⦄ := by
  unfold signature.roles.neutral
  step*

theorem decisive_runs (w : World g r.scopes r.facts r.map R) {n : graph.Node} (kept : Kept g r.map R n)
    {o : Option graph.Rows} (low : ∀ i, o = some i → i.val < g.rows.val.length) :
    signature.roles.decisive g r n o ⦃ _b => True ⦄ := by
  unfold signature.roles.decisive
  step*

attribute [scoped step] neutral_runs decisive_runs

end RustM4.Configured.SourceChoosing
