import Proofs.M4.ListedMembers

/-! Detection rebuilds expressions and publishes new row and parameter
handles. Track the ordered classification of the entire body table through
each returned graph, including bodies absent from the scope order. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourceDetectedBranches

open Access.Root
open Access.Placement.Pass (Output uncurryPair)

private def classification (b : graph.Algorithm) := (b.kind,b.pending)

private def classes (g : graph.Graph) := g.bodies.val.map classification

private abbrev Preserved (g : graph.Graph) {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => classes (Output.arena p) = classes g) call

variable {g : graph.Graph} {α β : Type}

private theorem finish [Output α] (p : α) (same : classes (Output.arena p) = classes g) :
    Preserved g (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact same

private theorem skipValue [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Preserved g (k a)) : Preserved g (Aeneas.Std.bind m k) := by
  intro p call
  obtain ⟨a,_,rest⟩ := returned call
  exact tail a p rest

private theorem chain [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Preserved g m) (tail : ∀ a, Preserved (Output.arena a) (k a)) :
    Preserved g (Aeneas.Std.bind m k) := by
  intro p call
  obtain ⟨a,step,rest⟩ := returned call
  exact (tail a p rest).trans (first a step)

/-- The successful edit supplies the original slot and its write-back
function. Mapping the write replaces that slot by its own classification. -/
private theorem edited {i a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm) (same : classification b = classification a) :
    classes (back b) = classes g := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  obtain ⟨lt,atSlot⟩ := List.getElem?_eq_some_iff.mp read
  have bound : i.val < (g.bodies.val.map classification).length := by simpa using lt
  simp only [classes,Lowering.put,RustM3.write_val,List.map_set]
  rw [same,← atSlot,← List.getElem_map classification (h := bound),List.set_getElem_self]

private theorem rows (g xs) : Preserved g (graph.Graph.bundle g xs) := by
  unfold graph.Graph.bundle
  apply skipValue
  intro
  apply finish
  rfl

private theorem bundle (m g r) : Preserved g (overlay.Map.bundle m g r) := by
  unfold overlay.Map.bundle
  repeat' first
    | apply rows | (apply finish; rfl)
    | (apply skipValue; port_arg)
    | simp only [uncurryPair]
    | split

private theorem copied (m g n term) : Preserved g (overlay.Map.from m g n term) := by
  unfold overlay.Map.from
  repeat' (apply skipValue; intro)
  apply finish
  rfl

private theorem comparison (m g tail) : Preserved g (overlay.Map.comparison m g tail) := by
  unfold overlay.Map.comparison
  repeat' first
    | (apply finish; rfl)
    | (apply skipValue; port_arg)
    | simp only [uncurryPair]
    | split

set_option maxHeartbeats 850000 in
private theorem children (m g n) : Preserved g (overlay.Map.children m g n) := by
  unfold overlay.Map.children
  repeat' first
    | apply copied | apply bundle | apply comparison
    | (apply finish; rfl)
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | split

private theorem spread (m g n marker) : Preserved g (overlay.Map.spread m g n marker) := by
  unfold overlay.Map.spread
  apply skipValue
  intro e
  apply chain
  · unfold graph.Graph.expression
    apply skipValue
    intro
    apply finish
    rfl
  rintro ⟨new,h⟩
  apply skipValue
  intro
  apply finish
  rfl

private theorem lowered (m g n k r fb args) :
    Preserved g (overlay.Map.lowered m g n k r fb args) := by
  unfold overlay.Map.lowered
  repeat' first
    | apply copied | apply rows | apply spread
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | split

private theorem edge (m g f s n) : Preserved g (overlay.Map.detect_edge m g f s n) := by
  unfold overlay.Map.detect_edge
  repeat' first
    | apply lowered | apply children
    | (apply finish; rfl)
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | split

set_option maxHeartbeats 750000 in
private theorem detector (m g f s n) : Preserved g (overlay.Map.detector m g f s n) := by
  unfold overlay.Map.detector
  repeat' first
    | apply edge | apply children | apply copied
    | (apply skipValue; port_arg)
    | split

private theorem occurrences (f s v) :
    ∀ m g i, Preserved g (overlay.Map.level_loop0 m g f s v i) := by
  apply overlay.Map.level_loop0.fixpoint_induct f s v
    (motive := fun loop => ∀ m g i, Preserved g (loop m g i))
  · frame_admissible
  intro loop ih m g i
  dsimp only
  repeat' first
    | apply ih | apply detector
    | (apply finish; rfl)
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | split

/-- Publication changes the opens and output of the body read by the edit. -/
private theorem publish (m g i) : Preserved g (overlay.Map.publish m g i) := by
  unfold overlay.Map.publish
  apply skipValue
  intro a
  refine chain (bundle _ _ _) ?_
  rintro ⟨targets,g₁⟩
  refine chain (bundle _ _ _) ?_
  rintro ⟨out,g₂⟩ h call
  obtain ⟨⟨b,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  exact edited edit {b with opens := targets, output := out} rfl

private theorem containers (m id) :
    ∀ it g prior, Preserved g (overlay.Map.level_loop1 it m g id prior) := by
  apply overlay.Map.level_loop1.fixpoint_induct m id
    (motive := fun loop => ∀ it g prior, Preserved g (loop it g prior))
  · frame_admissible
  intro loop ih it g prior
  dsimp only
  repeat' first
    | apply ih | apply publish
    | (apply finish; rfl)
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | simp only [uncurryPair]
    | split

private theorem signature (g patterns) : Preserved g (graph.Graph.signature g patterns) := by
  unfold graph.Graph.signature
  repeat' (apply skipValue; intro)
  apply finish
  rfl

/-- After publishing the containers and the level itself, the nonempty
input path installs a new parameter handle in the returned body. -/
private theorem level (m g f s id) : Preserved g (overlay.Map.level m g f s id) := by
  unfold overlay.Map.level
  apply skipValue
  intro l
  refine chain (occurrences _ _ _ _ _ _) ?_
  rintro ⟨m₁,g₁⟩
  apply skipValue
  intro it
  refine chain (containers _ _ _ _ _) ?_
  rintro ⟨g₂,j⟩
  refine chain (publish _ _ _) ?_
  intro g₃
  apply skipValue
  intro summary
  apply skipValue
  intro empty
  split
  · apply finish
    rfl
  apply skipValue
  intro inputs
  apply skipValue
  intro patterns
  refine chain (signature _ _) ?_
  rintro ⟨params,g₄⟩ p call
  obtain ⟨⟨b,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  exact edited edit {b with parameters := params} rfl

private theorem levels (f v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it m g, Preserved g (overlay.Map.detect_loop it m g f v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply overlay.Map.detect_loop.fixpoint_induct f v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it m g, Preserved g (loop it m g))
  · frame_admissible
  intro loop ih it m g
  dsimp only
  apply skipValue
  rintro ⟨next,it'⟩
  simp only [uncurryPair]
  split
  · apply finish
    rfl
  refine chain (level _ _ _ _ _) ?_
  rintro ⟨m₁,g₁⟩
  apply ih

end SourceDetectedBranches

open SourceDetectedBranches in
theorem source_detected_branches {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
    {m u : overlay.Map} (call : overlay.Map.detect m g f s = .ok (u,h)) :
    h.bodies.val.map (fun b => (b.kind,b.pending)) =
      g.bodies.val.map (fun b => (b.kind,b.pending)) := by
  suffices kept : Preserved g (overlay.Map.detect m g f s) from kept _ call
  unfold overlay.Map.detect
  apply skipValue
  intro it
  apply levels

end RustM4.SourceAdmission
