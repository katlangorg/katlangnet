import Proofs.M4.SourceScheduledReadingsSignTables

/-! What names select during a settlement: stored owners only. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std Result katlang_kernel RustM2
open Access Access.Root

/-! ## What a name selects: the owner of a parameter is a level on the way up -/

variable {B : Nat}

sign_fun structure.solve.Changes.new (allowance) with () []

sign_fun structure.solve.Changes.wait (self source) with (self) []

sign_fun structure.solve.Changes.reserve (self count) with (self) []

sign_fun structure.solve.Changes.read (self) with (self) [structure.solve.Changes.reserve]

sign_fun structure.solve.Changes.observe (self source value) with (self)
  [structure.solve.Changes.wait,structure.solve.Changes.read]

sign_fun structure.queries.Facts.navigated (self arena via changes) with (self changes)
  [structure.solve.Changes.observe]

sign_fun structure.queries.receiver_of_binding (arena facts selected changes) with (facts selected
  changes) [structure.solve.Changes.observe]

sign_loop structure.opens.Facts.count_loop (self arena scopes id «name» changes «end» found i)
  fixed (self arena scopes id «name» «end») over (changes found i) with (self scopes changes)
  [structure.solve.Changes.read]

sign_fun structure.opens.Facts.count (self arena scopes id «name» changes) with (self scopes
  changes) [structure.opens.Facts.count_loop]

sign_fun structure.opens.Facts.offers (self arena scopes id «name» changes) with (self scopes
  changes) [structure.solve.Changes.wait,structure.opens.Facts.count]

sign_loop structure.opens.Facts.opened_loop (owner self arena scopes «name» changes
  earlier_pending) fixed (self arena scopes «name») over (owner changes earlier_pending) with
  (self scopes changes) [structure.solve.Changes.read,structure.opens.Facts.offers]

sign_fun structure.opens.Facts.opened (self arena scopes start «name» changes) with (self scopes
  changes) [structure.opens.Facts.opened_loop]

/-- Every owner on the way up from a stored level is stored. -/
theorem Sign.select_loop (self : scope.Scopes) («name» : graph.Name) (chain : scope.Chain)
    (h : Good B self) (current : Option graph.Instance)
    (low : ∀ o, current = some o → o.val < B) :
    Signing B (scope.Scopes.select_loop current self «name» chain) := by
  have all : ∀ current : Option graph.Instance, (∀ o, current = some o → o.val < B) →
      Returns (Good B) (scope.Scopes.select_loop current self «name» chain) := by
    refine scope.Scopes.select_loop.fixpoint_induct self «name» chain
      (motive := fun go => ∀ current : Option graph.Instance,
        (∀ o, current = some o → o.val < B) → Returns (Good B) (go current)) ?_ ?_
    · frame_admissible
    intro go run current low
    dsimp only
    cases current with
    | none => exact (Signing.ok (x := (none : Option scope.Declaration)) trivial).run
    | some owner =>
      refine (Signing.skip fun o _ => ?_).run
      cases o with
      | none =>
        refine (Sign.scope_Scopes_level h owner).step fun l ok => ⟨run l.parent fun o same => ?_⟩
        have found : Good B l := ok
        change (match l.parent with | some o => o.val < B | none => True) at found
        rw [same] at found
        exact found
      | some a =>
        cases a with
        | Parameter p => exact .ok (low owner rfl)
        | Property m => exact .ok (x := some (scope.Declaration.Property owner m)) trivial
  exact ⟨all current low⟩

theorem Sign.select (self : scope.Scopes) (start : graph.Instance) («name» : graph.Name)
    (chain : scope.Chain) (h : Good B self) (low : start.val < B) :
    Signing B (scope.Scopes.select self start «name» chain) := by
  unfold scope.Scopes.select
  exact select_loop self «name» chain h _ fun o same => by cases same; exact low

/-! ## The facts that a settlement starts with -/

sign_fun structure.opens.Offers.declare (self «name» body) with (self) []

sign_loop structure.Facts.publish_loop (iter self arena scopes id) fixed (arena scopes id) over
  (iter self) with (self scopes) [structure.opens.Offers.declare]

sign_fun structure.Facts.publish (self arena scopes id) with (self scopes)
  [structure.Facts.publish_loop]

sign_loop structure.Facts.collect_candidates_loop (iter self arena scopes id) fixed (arena scopes
  id) over (iter self) with (self scopes) []

sign_fun structure.Facts.collect_candidates (self arena scopes id) with (self scopes)
  [structure.Facts.collect_candidates_loop]

sign_loop structure.Facts.duplicates_loop0 (self arena scopes id properties repeated i) fixed (arena
  scopes id properties) over (self repeated i) with (self scopes) []

sign_loop structure.Facts.duplicates_loop1 (iter self arena id) fixed (arena id) over (iter self)
  with (self) []

sign_fun structure.Facts.duplicates (self arena scopes id) with (self scopes)
  [structure.Facts.duplicates_loop0,structure.Facts.duplicates_loop1]

sign_loop structure.Facts.census_loop (iter self arena family) fixed (arena family) over (iter self)
  with (self) []

sign_fun structure.Facts.census (self arena scopes id) with (self scopes)
  [structure.Facts.collect_candidates,structure.Facts.duplicates,structure.Facts.census_loop]

sign_fun structure.Facts.edit (self id) with (self) []

sign_fun structure.Reference.initial () with () []

sign_loop structure.opens.Offers.extend_loop (self arena) fixed (arena) over (self) with (self) []

sign_fun structure.opens.Offers.extend (self arena) with (self) [structure.opens.Offers.extend_loop]

sign_loop structure.Facts.extend_loop1 (v v1) fixed (v1) over (v) with (v)
  [structure.Reference.initial]

sign_loop structure.Facts.extend_loop2 (iter self v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3
  i4 i5 i6 v12 v13 known) fixed (v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13
  known) over (iter self) with (self v7) [structure.Facts.publish,structure.Facts.census,
  structure.Facts.edit]

sign_fun structure.Facts.extend (self arena scopes) with (self scopes) [structure.Facts.publish,
  structure.opens.Offers.extend,structure.Facts.extend_loop1,structure.Facts.extend_loop2]

/-! ## What the reads of a body select -/

sign_fun structure.queries.Facts.expression (self arena scopes n changes) with (self scopes changes)
  [structure.queries.Facts.navigated,structure.queries.receiver_of_binding]

sign_loop structure.queries.may_gain_parameter_loop (outer facts scopes «name» chain changes)
  fixed (facts scopes «name» chain changes) over (outer) with (facts scopes changes)
  [structure.solve.Changes.wait]

sign_fun structure.queries.may_gain_parameter (facts scopes owner «name» chain changes) with
  (facts scopes changes) [structure.queries.may_gain_parameter_loop]

theorem Sign.resolve (self : «structure».Facts) (arena : graph.Graph) (scopes : scope.Scopes)
    (owner : graph.Instance) («name» : graph.Name) (chain : scope.Chain)
    (changes : «structure».solve.Changes) (h : Good B self) (k : Good B scopes)
    (j : Good B changes) (low : owner.val < B) :
    Signing B («structure».queries.Facts.resolve self arena scopes owner «name» chain changes) := by
  unfold «structure».queries.Facts.resolve
  refine (select scopes owner «name» chain k low).step fun o ok => ?_
  cases o with
  | none =>
    sign_walk [structure_queries_may_gain_parameter,structure_opens_Facts_opened]
  | some d =>
    cases d with
    | Parameter id p => exact .ok ⟨ok,j⟩
    | Property a m => sign_walk []

sign_loop structure.opens.Facts.keep_loop (self changes i) fixed () over (self changes i) with (self
  changes) []

sign_fun structure.opens.Facts.keep (self changes) with (self changes)
  [structure.opens.Facts.keep_loop]

theorem Sign.reads_loop (arena : graph.Graph) (scopes : scope.Scopes) (id : graph.Instance)
    (k : Good B scopes) (low : Good B («structure».Resolution.Parameter id)) :
    ∀ iter self changes, Good B self → Good B changes → Signing B
      («structure».queries.Facts.reads_loop iter self arena scopes id changes) := by
  have all : ∀ iter self changes, Good B self → Good B changes → Returns (Good B)
      («structure».queries.Facts.reads_loop iter self arena scopes id changes) := by
    refine «structure».queries.Facts.reads_loop.fixpoint_induct arena scopes id
      (motive := fun go => ∀ iter self changes, Good B self → Good B changes →
        Returns (Good B) (go iter self changes)) ?_ ?_
    · frame_admissible
    intro go run
    have ih : ∀ iter self changes, Good B self → Good B changes →
        Signing B (go iter self changes) := fun _ _ _ h j => ⟨run _ _ _ h j⟩
    intro iter self changes h j
    refine Signing.run (B := B) ?_
    dsimp only
    sign_walk [ih,resolve,structure_opens_Facts_opened,structure_opens_Facts_keep]
  exact fun iter self changes h j => ⟨all iter self changes h j⟩

theorem level_bound {s : scope.Scopes} {i : graph.Instance} {l : scope.Level} (h : Good B s)
    (run : scope.Scopes.level s i = .ok l) : i.val < B :=
  Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (level_low run)).1 h.1

theorem Sign.structure_queries_Facts_reads (self : «structure».Facts) (arena : graph.Graph)
    (scopes : scope.Scopes) (id : graph.Instance) (changes : «structure».solve.Changes)
    (h : Good B self) (k : Good B scopes) (j : Good B changes) :
    Signing B («structure».queries.Facts.reads self arena scopes id changes) := by
  unfold «structure».queries.Facts.reads
  exact .skip fun l read => .skip fun iter _ =>
    reads_loop arena scopes id k (level_bound k read) iter self changes h j

end RustM4.Configured.SourceScheduledReadings
