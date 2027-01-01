import Proofs.M4.ListedMembers
import Proofs.M4.RewriteOverlay
import Proofs.M4.ForestSigns

/-! The detection keeps the parameter list of a body or gives it a new list. So no body gets a list
that is nested in another one. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas.Std katlang_kernel

/-- Each body of `h` has the list of a body of `g`, or a list that `g` does not store. -/
structure Renamed (g h : graph.Graph) : Prop where
  longer : g.patterns.val.length ≤ h.patterns.val.length
  lists : ∀ b ∈ h.bodies.val, (∃ a ∈ g.bodies.val, b.parameters = a.parameters) ∨
    g.patterns.val.length ≤ b.parameters.val

namespace Renaming

open Access.Root
open Access.Placement.Pass (Output uncurryPair)

variable {g h k : graph.Graph} {α β : Type}

private theorem trans (a : Renamed g h) (b : Renamed h k) : Renamed g k := by
  refine ⟨a.longer.trans b.longer,fun x hit => ?_⟩
  rcases b.lists x hit with ⟨y,mem,eq⟩ | new
  · rcases a.lists y mem with ⟨z,mem,same⟩ | new
    · exact .inl ⟨z,mem,eq.trans same⟩
    · exact .inr (eq ▸ new)
  · exact .inr (a.longer.trans new)

private theorem still (bodies : h.bodies = g.bodies) (patterns : h.patterns = g.patterns) : Renamed g h :=
  ⟨by rw [patterns],fun b hit => .inl ⟨b,bodies ▸ hit,rfl⟩⟩

private abbrev Preserved (g : graph.Graph) {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => Renamed g (Output.arena p)) call

private theorem finish [Output α] (p : α) (bodies : (Output.arena p).bodies = g.bodies)
    (patterns : (Output.arena p).patterns = g.patterns) : Preserved g (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact still bodies patterns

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
  exact trans (first a step) (tail a p rest)

/-- A changed body keeps its list or gets a new one. -/
private theorem edited {i a back} (edit : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (list : b.parameters = a.parameters ∨ h.patterns.val.length ≤ b.parameters.val)
    (bodies : g.bodies = h.bodies) (more : h.patterns.val.length ≤ g.patterns.val.length) :
    Renamed h (back b) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  refine ⟨more,fun x hit => ?_⟩
  simp only [Lowering.put,RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with old | rfl
  · exact .inl ⟨x,bodies ▸ old,rfl⟩
  · exact list.imp_left fun same => ⟨a,bodies ▸ List.mem_of_getElem? read,same⟩

private theorem rows (g xs) : Preserved g (graph.Graph.bundle g xs) := by
  unfold graph.Graph.bundle
  apply skipValue
  intro
  apply finish <;> rfl

private theorem bundle (m g r) : Preserved g (overlay.Map.bundle m g r) := by
  unfold overlay.Map.bundle
  repeat' first
    | apply rows | (apply finish <;> rfl)
    | (apply skipValue; port_arg)
    | simp only [uncurryPair]
    | split

private theorem copied (m g n term) : Preserved g (overlay.Map.from m g n term) := by
  unfold overlay.Map.from
  repeat' (apply skipValue; intro)
  apply finish <;> rfl

private theorem comparison (m g tail) : Preserved g (overlay.Map.comparison m g tail) := by
  unfold overlay.Map.comparison
  repeat' first
    | (apply finish <;> rfl)
    | (apply skipValue; port_arg)
    | simp only [uncurryPair]
    | split

set_option maxHeartbeats 850000 in
private theorem children (m g n) : Preserved g (overlay.Map.children m g n) := by
  unfold overlay.Map.children
  repeat' first
    | apply copied | apply bundle | apply comparison
    | (apply finish <;> rfl)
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
    apply finish <;> rfl
  rintro ⟨new,h⟩
  apply skipValue
  intro
  apply finish <;> rfl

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
    | (apply finish <;> rfl)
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
    | (apply finish <;> rfl)
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | split

/-- Publication changes the opens and the output of one body. -/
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
  exact edited edit {b with opens := targets, output := out} (.inl rfl) rfl le_rfl

private theorem containers (m id) :
    ∀ it g prior, Preserved g (overlay.Map.level_loop1 it m g id prior) := by
  apply overlay.Map.level_loop1.fixpoint_induct m id
    (motive := fun loop => ∀ it g prior, Preserved g (loop it g prior))
  · frame_admissible
  intro loop ih it g prior
  dsimp only
  repeat' first
    | apply ih | apply publish
    | (apply finish <;> rfl)
    | (apply chain; rotate_left; port_arg)
    | (apply skipValue; port_arg)
    | simp only [uncurryPair]
    | split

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
  · apply finish <;> rfl
  apply skipValue
  intro inputs
  apply skipValue
  intro patterns p call
  obtain ⟨⟨params,g₄⟩,signature,call⟩ := returned call
  simp only [uncurryPair] at call
  obtain ⟨⟨b,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨bodies,place,more,_⟩ := Configured.Absent.Forest.signed signature
  have grown : Renamed (g₃ : graph.Graph) (back {b with parameters := params}) :=
    edited edit _ (.inr (by change _ ≤ params.val; omega)) bodies (by omega)
  exact grown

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
  · apply finish <;> rfl
  refine chain (level _ _ _ _ _) ?_
  rintro ⟨m₁,g₁⟩
  apply ih

end Renaming

open Renaming in
/-- Each body of a detected program has the list of a loaded body, or a new list. -/
theorem detected_lists {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {m u : overlay.Map}
    (call : overlay.Map.detect m g f s = .ok (u,h)) : Renamed g h := by
  suffices kept : Preserved g (overlay.Map.detect m g f s) from kept _ call
  unfold overlay.Map.detect
  apply skipValue
  intro it
  apply levels

end RustM4.Configured.SourceKeeping
