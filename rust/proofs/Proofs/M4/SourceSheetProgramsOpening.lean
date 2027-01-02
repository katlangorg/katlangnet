import Proofs.M4.SourceSheetProgramsDepth

/-! The first analysis of an accepted worksheet. The depth check passes
and the scope builder returns without a pending region. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Structural

variable {t : Text} {p : Parsed} {a : Analysis} {d : raw.Document} {b g v h : graph.Graph}
  {q : prelude.Prelude} {l : Loaded} {z : Analysis}

theorem Low.mono {p k j} (low : Low g p k) (le : k ≤ j) : Low g p j := by
  induction low generalizing j with
  | leaf read none_ => exact .leaf read none_
  | call read term _ _ one two =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
    exact .call read term (one (by omega)) (two (by omega))
  | spread read term _ one =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
    exact .spread read term (one (by omega))
  | block read term _ one =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
    exact .block read term (one (by omega))
  | rows read _ each =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
    exact .rows read fun x hit => each x hit (by omega)
  | patterns read _ each =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
    exact .patterns read fun x hit => each x hit (by omega)
  | body read form _ _ _ _ each opens output params =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
    exact .body read form (fun m hit p at_ => each m hit p at_ (by omega)) (opens (by omega))
      (output (by omega)) (params (by omega))

/-- Terms without operands. -/
theorem bare_leaf {n : graph.Node} {e k} (read : g.nodes.val[n.val]? = some e)
    (flat : Flat e.term) : Low g (.Expr n) k := by
  refine .leaf read fun xs eq => ?_
  generalize e.term = x at flat eq
  cases flat <;> cases Option.some.inj eq <;> rfl

theorem bundle_low {i : graph.Rows} {ns b k} (row : Bundle g i ns)
    (each : ∀ n ∈ ns, Low g (.Expr n) k) : Low g (.Rows i b) (k+1) := by
  obtain ⟨v,read,rfl⟩ := row
  exact .rows read each

private theorem inner_low {k n w} (x : Inner g k n w) : Low g (.Expr n) 2 := by
  cases x with
  | constant get a _ => exact bare_leaf get (flat_atom a)
  | nested get form _ f r =>
    obtain ⟨y,at_,eq⟩ := f
    exact .call get form (bare_leaf at_ (by rw [eq]; exact .read _)) (bundle_low r (by simp))

private theorem item_low {ps n w k} (x : Item t g ps n w) : Low g (.Expr n) k := by
  cases x with
  | constant get a _ => exact bare_leaf get (flat_atom a)
  | read get form => exact bare_leaf get (by rw [form]; exact .read _)

private theorem slot_low {k n w} (x : Slot g k n w) : Low g (.Expr n) 3 := by
  cases x with
  | plain e => exact (inner_low e).mono (by omega)
  | spread get form e => exact .spread get form (inner_low e)

private theorem slots_low {k ns ws} (x : List.Forall₂ (Slot g k) ns ws) :
    ∀ n ∈ ns, Low g (.Expr n) 3 := by
  induction x with
  | nil => simp
  | cons head _ ih =>
    intro n hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact slot_low head
    · exact ih n later

theorem Scene.low {i x row c w} (s : Scene t g i x row c w)
    (blank : ∃ u, g.patterns.val[0]? = some u ∧ u.val = []) : Low g (.Body i) 7 := by
  obtain ⟨u,zero,nil⟩ := blank
  have none_ : ∀ k, Low g (.Patterns 0#usize) (k+1) := fun k =>
    .patterns (v := u) (by simpa using zero) (by simp [nil])
  cases s with
  | literal at_ main node atom =>
    refine .body at_ (by simp [payload,main.kind]) ?_ (bundle_low (k := 5) main.opens (by simp))
      (bundle_low (k := 5) main.output ?_) (by rw [main.head]; exact none_ _)
    · rw [main.members]; simp
    · intro n hit
      cases List.mem_singleton.mp hit
      exact bare_leaf node (flat_atom atom)
  | call at_ main clause =>
    refine .body at_ (by simp [payload,main.kind]) ?_ (bundle_low (k := 5) main.opens (by simp))
      (bundle_low (k := 5) main.output ?_) (by rw [main.head]; exact none_ _)
    · rw [main.members]
      intro m hit p read
      cases List.mem_singleton.mp hit
      cases Option.some.inj (read.symm.trans clause.member)
      refine .body clause.body (by simp [payload,clause.proc.kind]) (by rw [clause.proc.members]; simp)
        (bundle_low (k := 4) clause.proc.opens (by simp)) (bundle_low (k := 4) clause.proc.output ?_) ?_
      · intro n hit
        cases List.mem_singleton.mp hit
        exact item_low clause.item
      · obtain ⟨v,read,eq⟩ := clause.head.read
        refine .patterns read fun y hit => ?_
        rw [eq] at hit
        obtain ⟨n,get⟩ := List.mem_iff_getElem?.mp hit
        obtain ⟨_,_,_,_,_,kind,_⟩ := clause.head.plain n y get
        simp only [subgroup,kind,bare]
        exact none_ _
    · intro n hit
      cases List.mem_singleton.mp hit
      obtain ⟨y,read,form,_⟩ := clause.call.row
      obtain ⟨f,at_,eq⟩ := clause.call.callee
      exact .call (k := 4) read form (bare_leaf at_ (by rw [eq]; exact .read _))
        (bundle_low clause.call.args (slots_low clause.call.each))

/-- The source meter starts without a stop. This is the one fact about
the start that depends on the number of table entries. -/
abbrev Affordable (l : Loaded) : Prop := Configured.Absent.initialFailure l.program ordinary = none

/-- The state that `begin` hands to the passes. -/
structure Started (l : Loaded) (m : budget.Meter) (a : Analysis) : Prop where
  policy : Configured.Absent.Prepared l ordinary m none
  fields : Configured.Absent.Opened l m none a none
  run : katlang_kernel.begin l = .ok (a,none,l.root)
  clear : m.failure = none
  look : Configured.FirstLookup l a.scopes
  eager : a.scopes.regions.val = []
  early : a.scopes.inferred.entries.val = []

theorem Stages.opened {y row c} (x : Stages t p a d b g v q l z) (e : Loads t p d g l y row c)
    (room : Affordable l) : ∃ m s, Started l m s := by
  have image := SourceImage.no_table_image x.read blank_fits x.load
  obtain ⟨policy,quiet,enabled,_⟩ := Configured.Absent.configuration x.load
  have shape := Configured.Unloaded.local_shape x.read blank_fits x.load image (.inl rfl)
  obtain ⟨s,built,look,eager,early⟩ := Configured.Unloaded.indexed x.read blank_fits x.load
    image (.inl rfl) (by rw [policy]; exact room) shape
  have flat : l.program.levels.val = [] :=
    (Configured.Absent.available x.read blank_fits x.load).levels
  obtain ⟨reason,walk,_,form⟩ := Configured.Absent.source_walk x.read blank_fits x.load
  obtain ⟨n,layout,nodes,exactly,_⟩ := form _ e.root
  have inside : preflight.Part.Body 0#usize ∈ n.nodes := by
    rw [nodes]
    obtain ⟨body,hit⟩ : ∃ body, l.program.bodies.val[(0#usize : Usize).val]? = some body := by
      have scene := e.scene
      generalize p.worksheet = w at scene
      cases scene with
      | literal at_ _ _ _ => exact ⟨_,at_⟩
      | call at_ _ _ => exact ⟨_,at_⟩
    exact (Host.Storage.within _ _).mpr (List.getElem?_eq_some_iff.mp hit).1
  cases exactly.mpr ((e.scene.low e.blank).fits layout flat 7 _ _ inside (by omega))
  obtain ⟨m,first,_,cancel⟩ := Configured.source_meter l.program ordinary
  have ready : Configured.Absent.Prepared l ordinary m none :=
    ⟨policy,quiet,first,cancel,walk,image.outer x.read ParserRoom.Meter.parser_storage blank_fits⟩
  have clear := (Configured.source_initial_stop first).trans room
  have eq : Configured.Absent.entry l m none = l.root := by simp [Configured.Absent.entry,clear]
  obtain ⟨s',old,receipt,same⟩ := ready.enter (s := s) (by rwa [eq])
  have first_ := receipt.initial
  rw [e.known] at first_
  subst first_
  exact ⟨m,s',ready,receipt,eq ▸ receipt.run,clear,by rwa [same],by rwa [same],by rwa [same]⟩

end RustM4.Sheet.SourceSheetPrograms
