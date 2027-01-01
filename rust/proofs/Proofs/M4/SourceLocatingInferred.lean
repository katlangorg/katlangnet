import Proofs.M4.SourceLocatingLoaded
import Proofs.M4.SourceSettlingWidths

/-! A detection gives a new list of captures to an inferred body with inputs.
Every other inferred body keeps the empty list of the loaded program. -/

namespace RustM4.Configured.SourceLocating

open Aeneas Aeneas.Std Result katlang_kernel
open SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom)

namespace Inferring

open Access.Root
open Access.Placement.Pass (Output uncurryPair)

/-- An inferred body has the empty list or one of the lists from the place `n` on. -/
private def Fits (n : Nat) (g : graph.Graph) : Prop :=
  n ≤ g.patterns.val.length ∧ ∀ b ∈ g.bodies.val, b.kind = .Inferred →
    b.parameters.val = 0 ∨ n ≤ b.parameters.val ∧ b.parameters.val < g.patterns.val.length

private abbrev Preserved (n : Nat) (g : graph.Graph) {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => Fits n g → Fits n (Output.arena p)) call

variable {n : Nat} {g : graph.Graph} {α β : Type}

private theorem finish [Output α] (p : α) (same : Fits n g → Fits n (Output.arena p)) :
    Preserved n g (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact same

private theorem skipValue [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Preserved n g (k a)) : Preserved n g (Aeneas.Std.bind m k) := by
  intro p call
  obtain ⟨a,_,rest⟩ := returned call
  exact tail a p rest

private theorem chain [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Preserved n g m) (tail : ∀ a, Preserved n (Output.arena a) (k a)) :
    Preserved n g (Aeneas.Std.bind m k) := by
  intro p call
  obtain ⟨a,step,rest⟩ := returned call
  exact fun fits => tail a p rest (first a step fits)

/-- A body that is written back keeps its list or takes one from the place `n` on. -/
private theorem edited {i a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm) (kind : b.kind = a.kind)
    (list : b.parameters = a.parameters ∨ n ≤ b.parameters.val ∧
      b.parameters.val < g.patterns.val.length) (fits : Fits n g) : Fits n (back b) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  refine ⟨fits.1,fun x hit free => ?_⟩
  simp only [Lowering.put,RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with hit | rfl
  · exact fits.2 x hit free
  rcases list with same | new
  · rw [same]
    exact fits.2 a (List.mem_of_getElem? read) (kind ▸ free)
  exact .inr new

private theorem rows (g xs) : Preserved n g (graph.Graph.bundle g xs) := by
  unfold graph.Graph.bundle
  apply skipValue
  intro
  apply finish
  exact id

private theorem bundle (m g r) : Preserved n g (overlay.Map.bundle m g r) := by
  unfold overlay.Map.bundle
  repeat' first
    | apply rows | (apply finish; exact id)
    | (apply skipValue; port_arg)
    | simp only [uncurryPair]
    | split

private theorem copied (m g x term) : Preserved n g (overlay.Map.from m g x term) := by
  unfold overlay.Map.from
  repeat' (apply skipValue; intro)
  apply finish
  exact id

private theorem comparison (m g tail) : Preserved n g (overlay.Map.comparison m g tail) := by
  unfold overlay.Map.comparison
  repeat' first
    | (apply finish; exact id)
    | (apply skipValue; port_arg)
    | simp only [uncurryPair]
    | split

set_option maxHeartbeats 850000 in
private theorem children (m g x) : Preserved n g (overlay.Map.children m g x) := by
  unfold overlay.Map.children
  repeat' first
    | apply copied | apply bundle | apply comparison
    | (apply finish; exact id)
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | split

private theorem spread (m g x marker) : Preserved n g (overlay.Map.spread m g x marker) := by
  unfold overlay.Map.spread
  apply skipValue
  intro e
  apply chain
  · unfold graph.Graph.expression
    apply skipValue
    intro
    apply finish
    exact id
  rintro ⟨new,h⟩
  apply skipValue
  intro
  apply finish
  exact id

private theorem lowered (m g x k r fb args) :
    Preserved n g (overlay.Map.lowered m g x k r fb args) := by
  unfold overlay.Map.lowered
  repeat' first
    | apply copied | apply rows | apply spread
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | split

private theorem edge (m g f s x) : Preserved n g (overlay.Map.detect_edge m g f s x) := by
  unfold overlay.Map.detect_edge
  repeat' first
    | apply lowered | apply children
    | (apply finish; exact id)
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | split

set_option maxHeartbeats 750000 in
private theorem detector (m g f s x) : Preserved n g (overlay.Map.detector m g f s x) := by
  unfold overlay.Map.detector
  repeat' first
    | apply edge | apply children | apply copied
    | (apply skipValue; port_arg)
    | split

private theorem occurrences (f s v) :
    ∀ m g i, Preserved n g (overlay.Map.level_loop0 m g f s v i) := by
  apply overlay.Map.level_loop0.fixpoint_induct f s v
    (motive := fun loop => ∀ m g i, Preserved n g (loop m g i))
  · frame_admissible
  intro loop ih m g i
  dsimp only
  repeat' first
    | apply ih | apply detector
    | (apply finish; exact id)
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | split

private theorem publish (m g i) : Preserved n g (overlay.Map.publish m g i) := by
  unfold overlay.Map.publish
  apply skipValue
  intro a
  refine chain (bundle _ _ _) ?_
  rintro ⟨targets,g₁⟩
  refine chain (bundle _ _ _) ?_
  rintro ⟨out,g₂⟩ h call
  obtain ⟨⟨b,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  exact edited edit {b with opens := targets, output := out} rfl (.inl rfl)

private theorem containers (m i) :
    ∀ it g prior, Preserved n g (overlay.Map.level_loop1 it m g i prior) := by
  apply overlay.Map.level_loop1.fixpoint_induct m i
    (motive := fun loop => ∀ it g prior, Preserved n g (loop it g prior))
  · frame_admissible
  intro loop ih it g prior
  dsimp only
  repeat' first
    | apply ih | apply publish
    | (apply finish; exact id)
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | simp only [uncurryPair]
    | split

/-- A new list stands at the end of its table. -/
private theorem signed {ps h} {r : graph.Patterns}
    (call : graph.Graph.signature g ps = .ok (r,h)) (fits : Fits n g) :
    Fits n h ∧ n ≤ r.val ∧ r.val < h.patterns.val.length := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨list,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have size : list.val.length = g.patterns.val.length + 1 := by rw [appended push]; simp
  have low := fits.1
  refine ⟨⟨?_,fun b hit free => ?_⟩,?_,?_⟩
  · change n ≤ list.val.length
    omega
  · rcases fits.2 b hit free with zero | new
    · exact .inl zero
    refine .inr ⟨new.1,?_⟩
    change _ < list.val.length
    omega
  · simpa using low
  change (alloc.vec.Vec.len g.patterns).val < list.val.length
  rw [size]
  simp

/-- The body of a level with inputs takes its new list. -/
private theorem level (m g f s i) : Preserved n g (overlay.Map.level m g f s i) := by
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
    exact id
  apply skipValue
  intro inputs
  apply skipValue
  intro patterns p call fits
  obtain ⟨⟨params,g₄⟩,sign,call⟩ := returned call
  obtain ⟨⟨b,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨next,low,high⟩ := signed sign fits
  exact edited edit {b with parameters := params} rfl (.inr ⟨low,high⟩) next

private theorem levels (f v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ it m g, Preserved n g
    (overlay.Map.detect_loop it m g f v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply overlay.Map.detect_loop.fixpoint_induct f v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it m g, Preserved n g (loop it m g))
  · frame_admissible
  intro loop ih it m g
  dsimp only
  apply skipValue
  rintro ⟨next,it'⟩
  simp only [uncurryPair]
  split
  · apply finish
    exact id
  refine chain (level _ _ _ _ _) ?_
  rintro ⟨m₁,g₁⟩
  apply ih

/-- A detection gives lists from the place `n` on to inferred bodies. -/
private theorem detected {m u : overlay.Map} {f : «structure».Facts} {s : scope.Scopes}
    {h : graph.Graph}
    (call : overlay.Map.detect m g f s = .ok (u,h)) : Fits n g → Fits n h := by
  suffices kept : Preserved n g (overlay.Map.detect m g f s) from kept _ call
  unfold overlay.Map.detect
  apply skipValue
  intro it
  apply levels

end Inferring

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map}

/-- An inferred body of a detected program has a flat list of captures. -/
theorem source_inferred_lists (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    ∀ x ∈ g.bodies.val, x.kind = .Inferred →
      ∃ v, g.patterns.val[x.parameters.val]? = some v ∧ ∀ p ∈ v.val, ∃ b, p.kind = .Bind b := by
  have facts := SourceScheduledRewriting.detected_of narrow few state clean
  have input := state.toSettled.input
  have sound := Stock.input_sound Expansion.ParserJobs.source_parser_actions input
  obtain ⟨_,start⟩ := state.toSettled.start
  have same := (SourceScheduledSettlement.opened start).1
  rw [← same] at sound
  obtain ⟨_,x,_,detect,_⟩ := state
  have fits := Inferring.detected (n := a.program.patterns.val.length) (detect clean)
    ⟨le_rfl,fun b hit free => .inl (sound.idle b hit free)⟩
  intro b hit free
  rcases fits.2 b hit free with zero | ⟨low,high⟩
  · obtain ⟨v,read,empty⟩ := sound.blank
    obtain ⟨rest,table⟩ := facts.patterns
    refine ⟨v,?_,by simp [empty]⟩
    rw [zero,← table,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read
  exact ⟨_,List.getElem?_eq_getElem high,
    facts.flat _ _ low (List.getElem?_eq_getElem high)⟩

end RustM4.Configured.SourceLocating
