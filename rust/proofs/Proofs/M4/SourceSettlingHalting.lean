import Proofs.M4.SelectionFrame
import Proofs.M4.SourceScheduleResolve

/-! Only the record of a turn writes the interruption of a selection, and it
does so after a failed meter. All other steps of selection and sealing keep it. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel Access.Root

/-- The interruption inside a result. -/
private class Bears (α : Type) where
  mark : α → Option Usize

private instance : Bears signature.Selection := ⟨(·.interrupted)⟩
private instance : Bears (Option Usize) := ⟨id⟩
private instance (priority := high) {β : Type} : Bears (signature.Selection × β) :=
    ⟨(·.1.interrupted)⟩
private instance (priority := high) {β : Type} : Bears (Option Usize × β) := ⟨(·.1)⟩
private instance (priority := low) {α β : Type} [Bears β] : Bears (α × β) := ⟨fun x => Bears.mark
    x.2⟩

private abbrev Keeps {α : Type} [Bears α] (o : Option Usize) (r : Result α) : Prop :=
  Returns (fun x => Bears.mark x = o) r

variable {α β : Type} {o w : Option Usize}

private theorem held_on [Bears α] [Bears β] {m : Result α} {k : α → Result β} (one : Keeps w m)
    (same : w = o) (next : ∀ x, Bears.mark x = o → Keeps o (k x)) :
    Keeps o (Aeneas.Std.bind m k) := by
  intro v run
  obtain ⟨x,go,last⟩ := returned run
  exact next x ((one x go).trans same) v last

private theorem held_last [Bears α] {m : Result α} (one : Keeps w m) (same : w = o) : Keeps o m :=
  fun v run => (one v run).trans same

/-- A result that holds a whole selection. -/
private class Holds (α : Type) extends Bears α

private instance : Holds signature.Selection := {}
private instance (priority := high) {β : Type} : Holds (signature.Selection × β) := {}
private instance (priority := low) {α β : Type} [Holds β] : Holds (α × β) := {}

private theorem held_block [Holds α] [Bears β] {m : Result α} {k : α → Result β} (one : Keeps o m)
    (next : ∀ x, Bears.mark x = o → Keeps o (k x)) : Keeps o (Aeneas.Std.bind m k) :=
  held_on one rfl next

private theorem skipped [Bears β] {m : Result α} {k : α → Result β} (next : ∀ x, Keeps o (k x)) :
    Keeps o (Aeneas.Std.bind m k) := by
  intro v run
  obtain ⟨x,_,last⟩ := returned run
  exact next x v last

private theorem ended_held [Bears α] {x : α} (same : Bears.mark x = o) : Keeps o (.ok x) := by
  intro v run
  cases Result.ok_injective run
  exact same

private theorem never_held [Bears α] {e} : Keeps (α := α) o (.fail e) := by
  intro v run
  simp at run

local macro "held" e:term : tactic => `(tactic| first
  | (apply held_on; apply $e; (first | rfl | assumption); intro _ _)
  | (apply held_last; apply $e; (first | rfl | assumption)))

local macro "halt_step" : tactic => `(tactic| first
  | (refine ended_held ?_; first | rfl | assumption)
  | exact never_held
  | (refine held_block ?_ ?_; rotate_left; intro _ _)
  | (refine skipped ?_; intro _)
  | split
  | simp only [Access.Placement.Pass.uncurryPair,Function.uncurry])

private theorem sealSealUsesLoopHeld (arena) : ∀ self i,
    Keeps self.interrupted (signature.seal.Selection.seal_uses_loop self arena i) := by
  apply signature.seal.Selection.seal_uses_loop.fixpoint_induct arena
    (motive := fun loop => ∀ self i, Keeps self.interrupted (loop self i))
  · frame_admissible
  · intro loop ih self i
    dsimp only
    repeat' first | held ih | halt_step

private theorem sealSealUsesHeld : ∀ self arena start, Keeps self.interrupted
    (signature.seal.Selection.seal_uses self arena start) := by
  intro self arena start
  unfold signature.seal.Selection.seal_uses
  repeat' first | held sealSealUsesLoopHeld | halt_step

private theorem sealSealLoopHeld (b s i t i1 v1 v2 v3 v4 i2 i3 o arena scopes) : ∀ v meter i4,
    Keeps o (signature.seal.Selection.seal_loop b s v i t i1 v1 v2 v3 v4 i2 i3 o arena scopes meter
        i4) := by
  apply signature.seal.Selection.seal_loop.fixpoint_induct b s i t i1 v1 v2 v3 v4 i2 i3 o arena
      scopes
    (motive := fun loop => ∀ v meter i4, Keeps o (loop v meter i4))
  · frame_admissible
  · intro loop ih v meter i4
    dsimp only
    repeat' first | held ih | held sealSealUsesHeld | halt_step

private theorem sealSealHeld : ∀ self arena scopes meter, Keeps self.interrupted
    (signature.seal.Selection.seal self arena scopes meter) := by
  intro self arena scopes meter
  unfold signature.seal.Selection.seal
  repeat' first | held sealSealLoopHeld | halt_step

private theorem rolesMarkersSlotHeld : ∀ self arena refs choices paths n i, Keeps
    choices.interrupted (signature.roles.markers.Cursor.slot self arena refs choices paths n i) :=
    by
  intro self arena refs choices paths n i
  unfold signature.roles.markers.Cursor.slot
  repeat' first | halt_step

private theorem rolesMarkersScanLoop0Held (arena s f m paths) : ∀ iter self choices index known,
    Keeps choices.interrupted (signature.roles.markers.Cursor.scan_loop0 iter self arena s f m
        choices paths index known) := by
  apply signature.roles.markers.Cursor.scan_loop0.fixpoint_induct arena s f m paths
    (motive := fun loop => ∀ iter self choices index known, Keeps choices.interrupted (loop iter
        self choices index known))
  · frame_admissible
  · intro loop ih iter self choices index known
    dsimp only
    repeat' first | held ih | held rolesMarkersSlotHeld | halt_step

private theorem rolesMarkersScanLoop1Held (arena s f m paths) : ∀ iter self choices index known,
    Keeps choices.interrupted (signature.roles.markers.Cursor.scan_loop1 iter self arena s f m
        choices paths index known) := by
  apply signature.roles.markers.Cursor.scan_loop1.fixpoint_induct arena s f m paths
    (motive := fun loop => ∀ iter self choices index known, Keeps choices.interrupted (loop iter
        self choices index known))
  · frame_admissible
  · intro loop ih iter self choices index known
    dsimp only
    repeat' first | held ih | held rolesMarkersSlotHeld | halt_step

private theorem rolesMarkersScanHeld : ∀ self arena refs choices paths supply, Keeps
    choices.interrupted (signature.roles.markers.Cursor.scan self arena refs choices paths supply)
    := by
  intro self arena refs choices paths supply
  unfold signature.roles.markers.Cursor.scan
  repeat' first | held rolesMarkersScanLoop0Held | held rolesMarkersScanLoop1Held | halt_step

private theorem rolesMarkersSensitiveHeld : ∀ self arena refs paths n, Keeps self.interrupted
    (signature.roles.markers.Selection.sensitive self arena refs paths n) := by
  intro self arena refs paths n
  unfold signature.roles.markers.Selection.sensitive
  repeat' first | held rolesMarkersScanHeld | halt_step

private theorem rolesMarkersSensitiveBodyLoopHeld (arena paths id scopes facts map) : ∀ self j,
    Keeps self.interrupted (signature.roles.markers.Selection.sensitive_body_loop self arena paths
        id scopes facts map j) := by
  apply signature.roles.markers.Selection.sensitive_body_loop.fixpoint_induct arena paths id scopes
      facts map
    (motive := fun loop => ∀ self j, Keeps self.interrupted (loop self j))
  · frame_admissible
  · intro loop ih self j
    dsimp only
    repeat' first | held ih | held rolesMarkersSensitiveHeld | halt_step

private theorem rolesMarkersSensitiveBodyHeld : ∀ self arena scopes facts map paths id, Keeps
    self.interrupted (signature.roles.markers.Selection.sensitive_body self arena scopes facts map
    paths id) := by
  intro self arena scopes facts map paths id
  unfold signature.roles.markers.Selection.sensitive_body
  repeat' first | held rolesMarkersSensitiveBodyLoopHeld | halt_step

private theorem rolesMarkersMarkedLoopHeld (arena scopes p v v1 b i i1 i2 i3 i4 o b1 map paths) : ∀
    self i5,
    Keeps self.interrupted (signature.roles.markers.Selection.marked_loop self arena scopes p v v1 b
        i i1 i2 i3 i4 o b1 map paths i5) := by
  apply signature.roles.markers.Selection.marked_loop.fixpoint_induct arena scopes p v v1 b i i1 i2
      i3 i4 o b1 map paths
    (motive := fun loop => ∀ self i5, Keeps self.interrupted (loop self i5))
  · frame_admissible
  · intro loop ih self i5
    dsimp only
    repeat' first | held ih | held rolesMarkersSensitiveBodyHeld | halt_step

private theorem rolesMarkersMarkedHeld : ∀ self arena scopes facts map meter, Keeps self.interrupted
    (signature.roles.markers.Selection.marked self arena scopes facts map meter) := by
  intro self arena scopes facts map meter
  unfold signature.roles.markers.Selection.marked
  repeat' first | held rolesMarkersMarkedLoopHeld | halt_step

private theorem replayPublishLoopHeld (arena) : ∀ iter selection,
    Keeps selection.interrupted (signature.replay.Replay.publish_loop iter arena selection) := by
  apply signature.replay.Replay.publish_loop.fixpoint_induct arena
    (motive := fun loop => ∀ iter selection, Keeps selection.interrupted (loop iter selection))
  · frame_admissible
  · intro loop ih iter selection
    dsimp only
    repeat' first | held ih | halt_step

private theorem replayPublishHeld : ∀ self arena selection, Keeps selection.interrupted
    (signature.replay.Replay.publish self arena selection) := by
  intro self arena selection
  unfold signature.replay.Replay.publish
  repeat' first | held replayPublishLoopHeld | halt_step

private theorem replayResolveHeld : ∀ arena scopes map selection meter, Keeps selection.interrupted
    (signature.replay.resolve arena scopes map selection meter) := by
  intro arena scopes map selection meter
  unfold signature.replay.resolve
  repeat' first | held replayPublishHeld | halt_step

private theorem rolesBlocksHeld : ∀ self arena refs n meter, Keeps self.interrupted
    (signature.roles.Selection.blocks self arena refs n meter) := by
  intro self arena refs n meter
  unfold signature.roles.Selection.blocks
  repeat' first | halt_step

private theorem rolesLiftsHeld : ∀ self arena refs n meter, Keeps self.interrupted
    (signature.roles.Selection.lifts self arena refs n meter) := by
  intro self arena refs n meter
  unfold signature.roles.Selection.lifts
  repeat' first | held rolesBlocksHeld | halt_step

private theorem rolesBreaksPositionsHeld : ∀ self arena refs n slot meter, Keeps self.interrupted
    (signature.roles.Selection.breaks_positions self arena refs n slot meter) := by
  intro self arena refs n slot meter
  unfold signature.roles.Selection.breaks_positions
  repeat' first | held rolesLiftsHeld | halt_step

private theorem rolesReceiverKnownHeld : ∀ self arena refs n slot unsure meter, Keeps
    self.interrupted (signature.roles.Selection.receiver_known self arena refs n slot unsure meter)
    := by
  intro self arena refs n slot unsure meter
  unfold signature.roles.Selection.receiver_known
  repeat' first | held rolesBreaksPositionsHeld | halt_step

private theorem rolesEdgeHeld : ∀ self arena refs n receiver call meter, Keeps self.interrupted
    (signature.roles.Selection.edge self arena refs n receiver call meter) := by
  intro self arena refs n receiver call meter
  unfold signature.roles.Selection.edge
  repeat' first | held rolesReceiverKnownHeld | halt_step

private theorem rolesVisitHeld : ∀ self arena refs n slot stack meter, Keeps self.interrupted
    (signature.roles.Selection.visit self arena refs n slot stack meter) := by
  intro self arena refs n slot stack meter
  unfold signature.roles.Selection.visit
  repeat' first | held rolesBlocksHeld | held rolesEdgeHeld | halt_step

private theorem rolesWalkLoopHeld (arena s f m) : ∀ pending self order meter,
    Keeps self.interrupted (signature.roles.Selection.walk_loop pending self arena s f m order
        meter) := by
  apply signature.roles.Selection.walk_loop.fixpoint_induct arena s f m
    (motive := fun loop => ∀ pending self order meter, Keeps self.interrupted (loop pending self
        order meter))
  · frame_admissible
  · intro loop ih pending self order meter
    dsimp only
    repeat' first | held ih | held rolesBreaksPositionsHeld | held rolesVisitHeld | halt_step

private theorem rolesWalkHeld : ∀ self arena around start order meter, Keeps self.interrupted
    (signature.roles.Selection.walk self arena around start order meter) := by
  intro self arena around start order meter
  unfold signature.roles.Selection.walk
  repeat' first | held rolesWalkLoopHeld | halt_step

private theorem equationsReferencesLoop0Held (arena scopes facts map id) : ∀ self meter order index,
    Keeps self.interrupted (signature.equations.Selection.references_loop0 self arena scopes facts
        map id meter order index) := by
  apply signature.equations.Selection.references_loop0.fixpoint_induct arena scopes facts map id
    (motive := fun loop => ∀ self meter order index, Keeps self.interrupted (loop self meter order
        index))
  · frame_admissible
  · intro loop ih self meter order index
    dsimp only
    repeat' first | held ih | held rolesWalkHeld | halt_step

private theorem equationsReferencesHeld : ∀ self arena scopes facts map id meter, Keeps
    self.interrupted (signature.equations.Selection.references self arena scopes facts map id meter)
    := by
  intro self arena scopes facts map id meter
  unfold signature.equations.Selection.references
  repeat' first | held equationsReferencesLoop0Held | halt_step

private theorem equationsCloseLoopHeld (arena scopes facts map) : ∀ self meter i,
    Keeps self.interrupted (signature.equations.Selection.close_loop self arena scopes facts map
        meter i) := by
  apply signature.equations.Selection.close_loop.fixpoint_induct arena scopes facts map
    (motive := fun loop => ∀ self meter i, Keeps self.interrupted (loop self meter i))
  · frame_admissible
  · intro loop ih self meter i
    dsimp only
    repeat' first | held ih | held equationsReferencesHeld | halt_step

private theorem equationsCloseHeld : ∀ self arena scopes facts map meter, Keeps self.interrupted
    (signature.equations.Selection.close self arena scopes facts map meter) := by
  intro self arena scopes facts map meter
  unfold signature.equations.Selection.close
  repeat' first | held equationsCloseLoopHeld | halt_step

private theorem bundlesArrangeLoopHeld (map self arena scopes) : ∀ meter table seen walk,
    Keeps self.interrupted (signature.bundles.Selection.arrange_loop map self arena scopes meter
        table seen walk) := by
  apply signature.bundles.Selection.arrange_loop.fixpoint_induct map self arena scopes
    (motive := fun loop => ∀ meter table seen walk, Keeps self.interrupted (loop meter table seen
        walk))
  · frame_admissible
  · intro loop ih meter table seen walk
    dsimp only
    repeat' first | held ih | halt_step

private theorem bundlesArrangeHeld : ∀ self arena scopes map meter, Keeps self.interrupted
    (signature.bundles.Selection.arrange self arena scopes map meter) := by
  intro self arena scopes map meter
  unfold signature.bundles.Selection.arrange
  repeat' first | held bundlesArrangeLoopHeld | halt_step

private theorem prepareRewriteHeld : ∀ arena scopes facts map result meter, Keeps result.interrupted
    (signature.prepare_rewrite arena scopes facts map result meter) := by
  intro arena scopes facts map result meter
  unfold signature.prepare_rewrite
  repeat' first | held rolesMarkersMarkedHeld | held equationsCloseHeld | held bundlesArrangeHeld | held sealSealHeld | held replayResolveHeld | halt_step

private theorem prepareLoop0Held : ∀ self,
    Keeps self.interrupted (signature.Selection.prepare_loop0 self) := by
  apply signature.Selection.prepare_loop0.fixpoint_induct
    (motive := fun loop => ∀ self, Keeps self.interrupted (loop self))
  · frame_admissible
  · intro loop ih self
    dsimp only
    repeat' first | held ih | halt_step

private theorem prepareHeld : ∀ self, Keeps self.interrupted (signature.Selection.prepare self) :=
    by
  intro self
  unfold signature.Selection.prepare
  repeat' first | held prepareLoop0Held | halt_step

private theorem selectDiscardAnswersLoopHeld : ∀ iter self,
    Keeps self.interrupted (signature.select.Selection.discard_answers_loop iter self) := by
  apply signature.select.Selection.discard_answers_loop.fixpoint_induct
    (motive := fun loop => ∀ iter self, Keeps self.interrupted (loop iter self))
  · frame_admissible
  · intro loop ih iter self
    dsimp only
    repeat' first | held ih | halt_step

private theorem selectDiscardAnswersHeld : ∀ self keys, Keeps self.interrupted
    (signature.select.Selection.discard_answers self keys) := by
  intro self keys
  unfold signature.select.Selection.discard_answers
  repeat' first | held selectDiscardAnswersLoopHeld | halt_step

private theorem selectBoundariesLoop0Held (scopes region) : ∀ iter self,
    Keeps self.interrupted (signature.select.Selection.boundaries_loop0 iter self scopes region) :=
        by
  apply signature.select.Selection.boundaries_loop0.fixpoint_induct scopes region
    (motive := fun loop => ∀ iter self, Keeps self.interrupted (loop iter self))
  · frame_admissible
  · intro loop ih iter self
    dsimp only
    repeat' first | held ih | halt_step

private theorem selectBoundariesHeld : ∀ self scopes keys region, Keeps self.interrupted
    (signature.select.Selection.boundaries self scopes keys region) := by
  intro self scopes keys region
  unfold signature.select.Selection.boundaries
  repeat' first | held selectBoundariesLoop0Held | halt_step

private theorem selectRegionHeld : ∀ self arena scopes state groups parts meter, Keeps
    self.interrupted (signature.select.Selection.region self arena scopes state groups parts meter)
    := by
  intro self arena scopes state groups parts meter
  unfold signature.select.Selection.region
  repeat' first | halt_step

private theorem selectDeclineHeld : ∀ self keys links outcome, Keeps self.interrupted
    (signature.select.Selection.decline self keys links outcome) := by
  intro self keys links outcome
  unfold signature.select.Selection.decline
  repeat' first | halt_step

private theorem selectRefuseSeparatelyLoopHeld (groups) : ∀ iter self,
    Keeps self.interrupted (signature.select.Selection.refuse_separately_loop iter self groups) :=
        by
  apply signature.select.Selection.refuse_separately_loop.fixpoint_induct groups
    (motive := fun loop => ∀ iter self, Keeps self.interrupted (loop iter self))
  · frame_admissible
  · intro loop ih iter self
    dsimp only
    repeat' first | held ih | held selectDeclineHeld | halt_step

private theorem selectRefuseSeparatelyHeld : ∀ self groups region, Keeps self.interrupted
    (signature.select.Selection.refuse_separately self groups region) := by
  intro self groups region
  unfold signature.select.Selection.refuse_separately
  repeat' first | held selectRefuseSeparatelyLoopHeld | halt_step

private theorem selectChooseHeld : ∀ self state k answer, Keeps self.interrupted
    (signature.select.Selection.choose self state k answer) := by
  intro self state k answer
  unfold signature.select.Selection.choose
  repeat' first | halt_step

private theorem selectPublishLoopHeld (values) : ∀ iter self state,
    Keeps self.interrupted (signature.select.Selection.publish_loop iter self state values) := by
  apply signature.select.Selection.publish_loop.fixpoint_induct values
    (motive := fun loop => ∀ iter self state, Keeps self.interrupted (loop iter self state))
  · frame_admissible
  · intro loop ih iter self state
    dsimp only
    repeat' first | held ih | held selectChooseHeld | halt_step

private theorem selectPublishHeld : ∀ self state keys values, Keeps self.interrupted
    (signature.select.Selection.publish self state keys values) := by
  intro self state keys values
  unfold signature.select.Selection.publish
  repeat' first | held selectPublishLoopHeld | halt_step

private theorem selectJointHeld : ∀ self arena scopes state groups region meter, Keeps
    self.interrupted (signature.select.Selection.joint self arena scopes state groups region meter)
    := by
  intro self arena scopes state groups region meter
  unfold signature.select.Selection.joint
  repeat' first | held selectRefuseSeparatelyHeld | held selectDeclineHeld | held selectPublishHeld | held selectRegionHeld | halt_step

private theorem selectRecordLocalLoopHeld : ∀ iter self state,
    Keeps self.interrupted (signature.select.Selection.record_local_loop iter self state) := by
  apply signature.select.Selection.record_local_loop.fixpoint_induct
    (motive := fun loop => ∀ iter self state, Keeps self.interrupted (loop iter self state))
  · frame_admissible
  · intro loop ih iter self state
    dsimp only
    repeat' first | held ih | held selectChooseHeld | halt_step

private theorem selectRecordLocalHeld : ∀ self state keys, Keeps self.interrupted
    (signature.select.Selection.record_local self state keys) := by
  intro self state keys
  unfold signature.select.Selection.record_local
  repeat' first | held selectRecordLocalLoopHeld | halt_step

private theorem selectLocalLoopHeld (b s v i t i1 v1 v2 v3 v4 i2 i3 o state keys) : ∀ iter,
    Keeps o (signature.select.Selection.local_loop iter b s v i t i1 v1 v2 v3 v4 i2 i3 o state keys)
        := by
  apply signature.select.Selection.local_loop.fixpoint_induct b s v i t i1 v1 v2 v3 v4 i2 i3 o state
      keys
    (motive := fun loop => ∀ iter, Keeps o (loop iter))
  · frame_admissible
  · intro loop ih iter
    dsimp only
    repeat' first | held ih | held selectRecordLocalHeld | halt_step

private theorem selectLocalHeld : ∀ self arena scopes state keys meter, Keeps self.interrupted
    (signature.select.Selection.local self arena scopes state keys meter) := by
  intro self arena scopes state keys meter
  unfold signature.select.Selection.local
  repeat' first | held selectLocalLoopHeld | held selectPublishHeld | halt_step

private theorem selectUnitLoop0Held (scopes groups) : ∀ self arena state meter regions i,
    Keeps self.interrupted (signature.select.Selection.unit_loop0 self arena scopes state meter
        groups regions i) := by
  apply signature.select.Selection.unit_loop0.fixpoint_induct scopes groups
    (motive := fun loop => ∀ self arena state meter regions i, Keeps self.interrupted (loop self
        arena state meter regions i))
  · frame_admissible
  · intro loop ih self arena state meter regions i
    dsimp only
    repeat' first | held ih | held selectLocalHeld | halt_step

private theorem selectUnitLoop1Held (scopes groups) : ∀ iter self arena state meter,
    Keeps self.interrupted (signature.select.Selection.unit_loop1 iter self arena scopes state meter
        groups) := by
  apply signature.select.Selection.unit_loop1.fixpoint_induct scopes groups
    (motive := fun loop => ∀ iter self arena state meter, Keeps self.interrupted (loop iter self
        arena state meter))
  · frame_admissible
  · intro loop ih iter self arena state meter
    dsimp only
    repeat' first | held ih | held selectJointHeld | halt_step

private theorem selectUnitHeld : ∀ self arena scopes state keys meter, Keeps self.interrupted
    (signature.select.Selection.unit self arena scopes state keys meter) := by
  intro self arena scopes state keys meter
  unfold signature.select.Selection.unit
  repeat' first | held selectUnitLoop0Held | held selectUnitLoop1Held | halt_step

private theorem equationsSurveyLoopHeld (arena scopes facts map) : ∀ iter self meter,
    Keeps self.interrupted (signature.equations.Selection.survey_loop iter self arena scopes facts
        map meter) := by
  apply signature.equations.Selection.survey_loop.fixpoint_induct arena scopes facts map
    (motive := fun loop => ∀ iter self meter, Keeps self.interrupted (loop iter self meter))
  · frame_admissible
  · intro loop ih iter self meter
    dsimp only
    repeat' first | held ih | held equationsReferencesHeld | halt_step

private theorem equationsSurveyHeld : ∀ self arena scopes facts map keys meter, Keeps
    self.interrupted (signature.equations.Selection.survey self arena scopes facts map keys meter)
    := by
  intro self arena scopes facts map keys meter
  unfold signature.equations.Selection.survey
  repeat' first | held equationsSurveyLoopHeld | halt_step

/-- A clean turn keeps the interruption. -/
private theorem turn_kept : ∀ self i turn first,
    Keeps self.interrupted (signature.select.Selection.record_turn self i turn first none) := by
  intro self i turn first
  unfold signature.select.Selection.record_turn
  dsimp only
  repeat' halt_step

/-- A failed turn is the last one. -/
private theorem turn_stops {s v : signature.Selection} {i j q : Usize} {r : budget.Stop} {b : Bool}
    (run : signature.select.Selection.record_turn s i j q (some r) = .ok (b,v)) : b = false := by
  unfold signature.select.Selection.record_turn at run
  dsimp only at run
  split at run
  · obtain ⟨_,_,last⟩ := returned run
    split at last <;> cases Result.ok_injective last <;> rfl
  · cases Result.ok_injective run
    rfl

private theorem loop_halts (scopes facts map known order) : ∀ self arena meter state turn,
    Returns (fun x => x.1.interrupted = self.interrupted ∨ x.2.2.1.failure ≠ none)
      (signature.select.Selection.select_loop1 self arena scopes facts map meter known state order
        turn) := by
  apply signature.select.Selection.select_loop1.fixpoint_induct scopes facts map known order
    (motive := fun loop => ∀ self arena meter state turn,
      Returns (fun x => x.1.interrupted = self.interrupted ∨ x.2.2.1.failure ≠ none)
        (loop self arena meter state turn))
  · frame_admissible
  · intro loop ih self arena meter state turn out run
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact .inl rfl
    | some i =>
      dsimp only at run
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => simp at run
      | some set =>
        dsimp only at run
        obtain ⟨keys,_,run⟩ := returned run
        obtain ⟨⟨s1,m1⟩,one,run⟩ := returned run
        have k1 : s1.interrupted = self.interrupted := equationsSurveyHeld _ _ _ _ _ _ _ _ one
        simp only [uncurry_apply_pair] at run
        obtain ⟨s2,two,run⟩ := returned run
        have k2 : s2.interrupted = s1.interrupted := by
          split at two
          · exact selectBoundariesHeld _ _ _ _ _ two
          split at two
          · exact selectBoundariesHeld _ _ _ _ _ two
          · cases Result.ok_injective two
            rfl
        obtain ⟨⟨s3,g1,st1,m2⟩,three,run⟩ := returned run
        have k3 : s3.interrupted = s2.interrupted := selectUnitHeld _ _ _ _ _ _ _ three
        simp only [uncurry_apply_pair] at run
        obtain ⟨⟨b,s4⟩,four,run⟩ := returned run
        simp only [uncurry_apply_pair] at run
        cases fate : m2.failure with
        | none =>
          rw [fate] at four
          have k4 : s4.interrupted = s3.interrupted := turn_kept _ _ _ _ _ four
          have all := k4.trans (k3.trans (k2.trans k1))
          split at run
          · obtain ⟨_,_,run⟩ := returned run
            rcases ih _ _ _ _ _ _ run with same | bad
            · exact .inl (same.trans all)
            · exact .inr bad
          · simp only [fate,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
              ↓reduceIte] at run
            cases Result.ok_injective run
            exact .inl all
        | some r =>
          rw [fate] at four
          cases turn_stops four
          simp only [fate,core.option.Option.is_some,Option.isSome_some,Bool.false_eq_true,
            ↓reduceIte] at run
          obtain ⟨_,_,run⟩ := returned run
          cases Result.ok_injective run
          exact .inr (by simp [fate])

private theorem select_halts : ∀ self arena scopes facts map meter,
    Returns (fun x => x.1.interrupted = self.interrupted ∨ x.2.2.failure ≠ none)
      (signature.select.Selection.select self arena scopes facts map meter) := by
  intro self arena scopes facts map meter out run
  unfold signature.select.Selection.select at run
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨b,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_⟩,go,run⟩ := returned run
    cases Result.ok_injective run
    exact loop_halts _ _ _ _ _ _ _ _ _ _ _ go
  · cases Result.ok_injective run
    exact .inl rfl

/-- The selection that a resolution starts with. -/
theorem begin_idle {l : Loaded} {a : Analysis} {old root}
    (run : katlang_kernel.begin l = .ok (a,old,root)) :
    a.selection.finished = false ∧ a.selection.interrupted = none := by
  unfold katlang_kernel.begin at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,make,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,
    catalog.Catalog.new,bind_ok] at make
  cases Result.ok_injective make
  exact ⟨rfl,rfl⟩

/-- A selection that stopped at a pending unit leaves its meter failed. -/
theorem interrupted_fails {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m n : budget.Meter} {g h : graph.Graph} {t : overlay.Map}
    {c : signature.Selection} (state : Schedule.Chosen l a s f k m g t h c n)
    (halted : c.interrupted ≠ none) : n.failure ≠ none := by
  obtain ⟨⟨⟨_,⟨old,start⟩,_⟩,_⟩,run,skip⟩ := state
  by_cases clear : a.structural = none
  · have call := run clear
    unfold signature.complete at call
    obtain ⟨v,make,call⟩ := returned call
    have blank : v.interrupted = none := by
      unfold signature.Selection.reopen at make
      obtain ⟨_,_,make⟩ := returned make
      obtain ⟨_,_,make⟩ := returned make
      cases Result.ok_injective make
      rfl
    split at call
    · dsimp only at call
      split at call
      · cases Result.ok_injective call
        exact (halted blank).elim
      · obtain ⟨⟨_,_,m1⟩,_,call⟩ := returned call
        simp only [uncurry_apply_pair] at call
        obtain ⟨v2,ready,call⟩ := returned call
        have none2 : v2.interrupted = none := (prepareHeld _ _ ready).trans blank
        obtain ⟨⟨g2,v3,m2⟩,inner,call⟩ := returned call
        cases Result.ok_injective call
        change v3.interrupted ≠ none at halted
        split at inner
        · obtain ⟨⟨v4,g3,m3⟩,go,inner⟩ := returned inner
          simp only [uncurry_apply_pair] at inner
          have fate := select_halts _ _ _ _ _ _ _ go
          obtain ⟨b,_,inner⟩ := returned inner
          split at inner
          · cases Result.ok_injective inner
            rcases fate with same | bad
            · exact (halted (same.trans none2)).elim
            · exact bad
          · split at inner
            · rename_i fine
              have kept := prepareRewriteHeld _ _ _ _ _ _ _ inner
              rcases fate with same | bad
              · exact (halted (kept.trans (same.trans none2))).elim
              · exact (bad (by simpa [core.option.Option.is_none] using fine)).elim
            · cases Result.ok_injective inner
              rcases fate with same | bad
              · exact (halted (same.trans none2)).elim
              · exact bad
        · cases Result.ok_injective inner
          exact (halted none2).elim
    · cases Result.ok_injective call
      exact (halted blank).elim
  · rw [(skip clear).2.1] at halted
    exact (halted (begin_idle start).2).elim

end RustM4.Configured.SourceSettling
