import Proofs.M4.SourceChoosingZones

/-! While a unit is solved, the program gets new parameter lists and changes
in nothing else. This module says what every step of that search keeps, and
names the two facts about lists that the search needs. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceScheduledSettlement

/-- New parameter lists are the only difference. -/
structure Adds (g h : graph.Graph) : Prop where
  program : h = {g with patterns := h.patterns}
  patterns : g.patterns.val <+: h.patterns.val

/-- The word that a pattern holds itself: the name it binds, or its text. -/
def spelled (p : graph.Pattern) : Option graph.Name :=
  match p.kind with
  | .Bind b => some b.name
  | .Text n => some n
  | _ => none

/-- The words that a list holds itself are in `ns`, and a table can count
them. The source places of its patterns are in order. -/
def Listed (ns : List Nat) (ps : List graph.Pattern) : Prop :=
  ∀ p ∈ ps, (∀ x, spelled p = some x → x.val ∈ ns ∧ x.val + 1 < Usize.max) ∧
    Host.Bounds.Located p.written

/-- The walk of a stored parameter list has at most `M` patterns, and all
stored lists together hold at most `N` words of the program. -/
structure Shelf (g : graph.Graph) (M N : Nat) : Prop where
  finite : ∀ v ∈ g.patterns.val, ∃ xs, Patterns.Expansion g v.val xs ∧ xs.length ≤ M
  names : ∃ ns : List Nat, ns.length ≤ N ∧ (∀ x ∈ ns, x < g.names.words.val.length) ∧
    ∀ v ∈ g.patterns.val, Listed ns v.val

/-- Room for the search. A composition starts with the own list of its
equation. It adds each name and each stored group at most once, and `P` bounds
the lists before it. -/
structure Space (g : graph.Graph) (y : signature.System) (M N P : Nat) : Prop where
  own : ∀ e ∈ y.equations.val, ∀ v xs, g.patterns.val[e.own.val]? = some v →
    Patterns.Expansion g v.val xs → xs.length + N + P ≤ M
  walk : M < Usize.max
  lists : 4 * P + 6 ≤ Usize.max
  keys : 2 * y.equations.val.length ≤ Usize.max
  reads : 4 * reads y + 1 ≤ Usize.max

/-- While the meter is clean, the lists and the storage that is left stay
under `P`. The composition that breaks a limit may at most double them. -/
def Cap (P : Nat) (g : graph.Graph) (m : budget.Meter) : Prop :=
  (m.failure = none → g.patterns.val.length + (m.max_storage.val - m.storage.val) ≤ P) ∧
    g.patterns.val.length ≤ 2 * P + 2

/-- Both lists of an answer are stored. -/
def Shelved (g : graph.Graph) (a : signature.Answer) : Prop :=
  a.joined.val < g.patterns.val.length ∧ a.patterns.val < g.patterns.val.length

/-- The tables of a reading have one place for each equation, and their
answers are stored lists. -/
structure Cells (g : graph.Graph) (y : signature.System) (r : signature.rounds.Reading) : Prop where
  classes : r.classes.val.length = y.equations.val.length
  cells : r.cells.val.length = y.equations.val.length
  unassigned : r.unassigned.val.length = y.equations.val.length
  waiting : r.waiting.val.length = y.equations.val.length
  stored : ∀ a, some a ∈ r.cells.val → Shelved g a

/-- What a piece of the search leaves: more lists, a later meter and tables
that still fit. -/
structure Solved (M N P : Nat) (y : signature.System) (g : graph.Graph) (m : budget.Meter)
    (h : graph.Graph) (r : signature.rounds.Reading) (t : budget.Meter) : Prop where
  adds : Adds g h
  later : Later m t
  shelf : Shelf h M N
  cap : Cap P h t
  cells : Cells h y r

/-- A composition returns on stored answers. The answer is stored too. -/
def Composing : Prop := ∀ (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (t : overlay.Map) (R : graph.Node → Prop) (y : signature.System) (M N P : Nat)
    (e : signature.Equation) (xs : Slice signature.Answer),
  World g s f t R → Fit g y → Shelf g M N → Space g y M N P → g.patterns.val.length ≤ P →
  e ∈ y.equations.val → (∀ a ∈ xs.val, a.patterns.val < g.patterns.val.length) →
  signature.shapes.compose g s e xs ⦃ a h => Adds g h ∧ Shelf h M N ∧ Shelved h a ∧
    h.patterns.val.length ≤ 2 * g.patterns.val.length + 2 ⦄

/-- Two stored answers can be compared. -/
def Comparing : Prop := ∀ (g : graph.Graph) (M N : Nat) (a b : signature.Answer), Shelf g M N →
  M < Usize.max → a.patterns.val < g.patterns.val.length → b.patterns.val < g.patterns.val.length →
  signature.shapes.same g a b ⦃ _ => True ⦄

variable {g h k : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {y : signature.System} {M N P : Nat}

/-- A walk opens only stored lists. -/
theorem child_stored {ps xs : List graph.Pattern} (e : Patterns.Expansion g ps xs) {d : graph.Patterns} :
    ∀ p ∈ ps, Patterns.child p = some d → ∃ v, g.patterns.val[d.val]? = some v := by
  induction e with
  | empty => simp
  | node here _ _ _ rest =>
    intro p mem down
    rcases List.mem_cons.mp mem with rfl | old
    · rw [down] at here
      obtain ⟨v,read,_⟩ := here
      exact ⟨v,read⟩
    · exact rest p old down

/-- Every pattern on a shelf names a word and a list of the program. -/
theorem Shelf.bounds (h : Shelf g M N) : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p := by
  intro ps mem p hit
  obtain ⟨ns,_,low,all⟩ := h.names
  obtain ⟨word,place⟩ := all ps mem p hit
  obtain ⟨xs,walk,_⟩ := h.finite ps mem
  have below : ∀ d, Patterns.child p = some d → d.val < g.patterns.val.length := fun d down =>
    (List.getElem?_eq_some_iff.mp (child_stored walk p hit down).choose_spec).1
  refine ⟨?_,place⟩
  cases kind : p.kind
  case Bind b => exact low _ (word b.name (by simp [spelled,kind])).1
  case Text n => exact low _ (word n (by simp [spelled,kind])).1
  all_goals first | trivial | exact below _ (by simp [Patterns.child,kind])

theorem Adds.refl (g : graph.Graph) : Adds g g := ⟨rfl,List.prefix_refl _⟩

theorem Adds.trans (a : Adds g h) (b : Adds h k) : Adds g k :=
  ⟨by rw [b.program,a.program],a.patterns.trans b.patterns⟩

theorem Adds.count (a : Adds g h) : g.patterns.val.length ≤ h.patterns.val.length :=
  a.patterns.length_le

theorem Adds.kept (a : Adds g h) {i : Nat} {v} (read : g.patterns.val[i]? = some v) :
    h.patterns.val[i]? = some v := by
  obtain ⟨xs,eq⟩ := a.patterns
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1,read]

/-- A finite walk stays the same walk. -/
theorem Adds.expansion (a : Adds g h) {ps xs : List graph.Pattern} (e : Patterns.Expansion g ps xs) :
    Patterns.Expansion h ps xs := by
  induction e with
  | empty => exact .empty
  | node here _ _ below rest =>
    refine .node ?_ below rest
    unfold Patterns.Contents at here ⊢
    split at here
    · exact here
    · obtain ⟨v,read,eq⟩ := here
      exact ⟨v,a.kept read,eq⟩

/-- A stored list keeps its walk, whatever is stored later. -/
theorem Adds.same (a : Adds g h) (old : Shelf g M N) {i : Nat} {v} (read : g.patterns.val[i]? = some v)
    {xs : List graph.Pattern} (e : Patterns.Expansion h v.val xs) : Patterns.Expansion g v.val xs := by
  obtain ⟨zs,walk,_⟩ := old.finite v (List.mem_of_getElem? read)
  rwa [Patterns.Expansion.unique e (a.expansion walk)]

private theorem tall (a : Adds g h) {k : Nat} {n : graph.Node} (t : Tall g k n) : Tall h k n := by
  have eq := a.program
  induction t with
  | intro read _ _ member names block grace dot =>
    exact .intro (by rw [eq]; exact read) grace dot (by rw [eq]; exact member)
      (by rw [eq]; exact names) (by rw [eq]; exact block)

/-- A selection reads the program outside its parameter lists. -/
theorem World.adds (w : World g s f t R) (a : Adds g h) : World h s f t R := by
  have eq := a.program
  have nodes : h.nodes = g.nodes := by rw [eq]
  have bodies : h.bodies = g.bodies := by rw [eq]
  have members : h.members = g.members := by rw [eq]
  have rows : h.rows = g.rows := by rw [eq]
  refine ⟨⟨w.sources.low,fun n r => tall a (w.sources.walk n r),?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nodes] using w.sources.grace
  · simpa only [nodes] using w.sources.call
  · simpa only [nodes] using w.sources.dot
  · simpa only [members,bodies] using w.members
  · simpa only [rows,bodies] using w.outputs
  · simpa only [bodies] using w.levels
  · simpa only [bodies] using w.parents
  · simpa only [members] using w.entered
  · simpa only [bodies] using w.owners
  · simpa only [bodies] using w.summaries
  · intro x mem
    obtain ⟨row,link,endpoint,surface,direct,target,wait,providers,inputs⟩ := w.summed x mem
    refine ⟨fun n e => tall a (row n e),?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [SourceScheduledSettlement.Linked,bodies] using link
    · simpa only [Ended,bodies] using endpoint
    · simpa only [Spaced,bodies] using surface
    · simpa only [Spaced,bodies] using direct
    · simpa only [SourceScheduledSettlement.Within,bodies] using target
    · simpa only [SourceScheduledSettlement.Within,bodies] using wait
    · simpa only [bodies] using providers
    · simpa only [nodes] using inputs
  · intro r mem
    obtain ⟨resolution,route,receiver,written,provider⟩ := w.refers r mem
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [Selected,members] using resolution
    · simpa only [Routed,members] using route
    · simpa only [Spaced,bodies] using receiver
    · simpa only [SourceScheduledSettlement.Within,bodies] using written
    · simpa only [Provided,bodies] using provider
  · simpa only [members] using w.recovered
  · simpa only [bodies] using w.visible

theorem Fit.adds (fits : Fit g y) (a : Adds g h) : Fit h y := by
  have eq := a.program
  have nodes : h.nodes = g.nodes := by rw [eq]
  have bodies : h.bodies = g.bodies := by rw [eq]
  have aimed : ∀ {k x}, Aimed g k x → Aimed h k x := by
    intro k x ok
    cases x with
    | Equation e => exact ok
    | External ps => exact lt_of_lt_of_le ok a.count
  refine ⟨by rw [nodes]; exact fits.uses,by rw [bodies]; exact fits.signatures,by rw [bodies]; exact fits.rows,
    fun x mem => aimed (fits.known x mem),by simpa only [bodies] using fits.callees,?_,?_⟩
  · intro e mem
    have ok := fits.owners e mem
    exact ⟨by rw [bodies]; exact ok.1,lt_of_lt_of_le ok.2 a.count⟩
  · intro e mem r at'
    have ok := fits.reads e mem r at'
    exact ⟨by rw [nodes]; exact ok.1,by rw [bodies]; exact ok.2.1,aimed ok.2.2⟩

theorem Space.adds (room : Space g y M N P) (old : Shelf g M N) (fits : Fit g y) (a : Adds g h) :
    Space h y M N P := by
  refine ⟨?_,room.walk,room.lists,room.keys,room.reads⟩
  intro e mem v xs read walk
  obtain ⟨w,here⟩ : ∃ w, g.patterns.val[e.own.val]? = some w :=
    ⟨_,List.getElem?_eq_getElem (fits.owners e mem).2⟩
  cases Option.some.inj ((a.kept here).symm.trans read)
  exact room.own e mem _ xs here (a.same old here walk)

theorem Shelved.adds {x : signature.Answer} (h' : Shelved g x) (a : Adds g h) : Shelved h x :=
  ⟨lt_of_lt_of_le h'.1 a.count,lt_of_lt_of_le h'.2 a.count⟩

theorem Cells.adds {r : signature.rounds.Reading} (c : Cells g y r) (a : Adds g h) : Cells h y r :=
  ⟨c.classes,c.cells,c.unassigned,c.waiting,fun x mem => (c.stored x mem).adds a⟩

theorem Solved.trans {m t u : budget.Meter} {q r : signature.rounds.Reading}
    (a : Solved M N P y g m h q t) (b : Solved M N P y h t k r u) : Solved M N P y g m k r u :=
  ⟨a.adds.trans b.adds,a.later.trans b.later,b.shelf,b.cap,b.cells⟩

end RustM4.Configured.SourceChoosing
