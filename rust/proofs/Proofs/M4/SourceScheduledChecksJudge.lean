import Proofs.M4.SourceScheduledChecksArms
import Proofs.M4.SourceScheduledChecksCover
import Proofs.M4.SourceScheduledChecksEntered

/-! The state after completion as the checks see it. The premise speaks
about the analyzed program and the returned scopes. Identification changes
no address, and completion only pads the sites. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel Ownership SourceScheduledSettlement SourceImage.PropertyOwners

variable {p g : graph.Graph} {s t : scope.Scopes} {f : «structure».Facts}
  {l : Loaded} {a b : Analysis} {d : materialization.Deferred}

private theorem climbs (same : t.levels = s.levels) {k o} (h : Climb s k o) : Climb t k o := by
  induction h with
  | top k => exact .top k
  | up read _ ih => exact .up (same ▸ read) ih

/-- The padding records no further site. -/
theorem Covers.site (cov : Covers g s t) (n : Nat) (r : scope.Occurrence) :
    t.sites.val[n]? = some (some r) ↔ s.sites.val[n]? = some (some r) := by
  rw [cov.sites]
  by_cases low : n < s.sites.val.length
  · rw [List.getElem?_append_left low]
  · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : _ ≤ n),
      List.getElem?_replicate]
    split <;> simp

private theorem risen (cov : Covers g s t) {n} (h : Rising p s n) : Rising p t n := by
  induction h with
  | top free => exact .top fun r read => free r ((cov.site ..).mp read)
  | up read above held _ ih => exact .up ((cov.site ..).mpr read) above held ih

private theorem Covers.onward (cov : Covers g s t) (l : scope.Level) :
    onward t l = onward s l := by
  unfold SourceScheduledChecks.onward
  split
  · rename_i n _
    have key := cov.site n.val
    rcases one : s.sites.val[n.val]? with _ | _ | r <;>
      rcases two : t.sites.val[n.val]? with _ | _ | q <;> simp_all
  · rfl

private theorem Covers.upward (cov : Covers g s t) {k o} (h : Upward s k o) : Upward t k o := by
  induction h with
  | top k => exact .top k
  | up read _ ih =>
    have levels : t.levels = s.levels := by rw [cov.frame]
    refine .up (levels ▸ read) ?_
    rwa [cov.onward]

theorem Covers.ground (cov : Covers g s t) {h} (old : Ground p s h) : Ground p t h := by
  have levels : t.levels = s.levels := by rw [cov.frame]
  have order : t.order = s.order := by rw [cov.frame]
  have props : t.properties = s.properties := by rw [cov.frame]
  have one : t.inferred = s.inferred := by rw [cov.frame]
  have two : t.excluded = s.excluded := by rw [cov.frame]
  exact {
    levels := by rw [levels]; exact old.levels
    climb := fun i low => climbs levels (old.climb i low)
    occurrences := by rw [levels]; exact old.occurrences
    opens := by rw [order]; exact old.opens
    outputs := old.outputs
    members := old.members
    properties := by rw [props]; exact old.properties
    stored := by rw [props]; exact old.stored
    captures := cov.captures
    inferred := by rw [one]; exact old.inferred
    excluded := by rw [two]; exact old.excluded
    sites := fun n => risen cov (old.sites n)
    listed := by rw [order]; exact old.listed
    written := by rw [order,levels]; exact old.written }

/-- The bodies declare as many members as there are, each of them once, so
every member has a stored owner. -/
theorem owned (listed : Listed g) (once : Distinct g)
    (walk : Admit.Walk.total g = g.members.val.length) :
    ∀ m ∈ g.members.val, m.owner.val < g.bodies.val.length := by
  let slots := (g.bodies.val.flatMap (·.properties.val)).map (·.val)
  have address (j : Nat) (low : j < g.bodies.val.length) :
      ∃ i : graph.Instance, i.val = j := Lowering.address (low.trans_le g.bodies.property)
  have find {x} (hit : x ∈ g.bodies.val) : ∃ i : graph.Instance, g.bodies.val[i.val]? = some x := by
    obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨i,rfl⟩ := address j (List.getElem?_eq_some_iff.mp read).choose
    exact ⟨i,read⟩
  have unique : slots.Nodup := by
    refine List.Nodup.map (fun x y same => UScalar.eq_of_val_eq same) ?_
    rw [List.nodup_flatMap]
    refine ⟨fun x hit => ?_,List.pairwise_iff_getElem.mpr fun i j low high less => ?_⟩
    · obtain ⟨i,read⟩ := find hit
      exact once i x read
    · intro m one two
      obtain ⟨u,rfl⟩ := address i low
      obtain ⟨w,rfl⟩ := address j high
      obtain ⟨q,atM,first⟩ := listed.2 u _ (List.getElem?_eq_getElem low) m one
      obtain ⟨r,atN,second⟩ := listed.2 w _ (List.getElem?_eq_getElem high) m two
      cases Option.some.inj (atM.symm.trans atN)
      have := congrArg UScalar.val (first.symm.trans second)
      omega
  have inside : slots ⊆ List.range g.members.val.length := by
    intro k hit
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨x,stored,here⟩ := List.mem_flatMap.mp mem
    obtain ⟨i,read⟩ := find stored
    obtain ⟨_,atM,_⟩ := listed.2 i x read m here
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp atM).choose
  have same : slots.Perm (List.range g.members.val.length) := by
    refine (unique.subperm inside).perm_of_length_le ?_
    have count : slots.length = Admit.Walk.total g := by simp [slots,Admit.Walk.total]
    rw [count,walk,List.length_range]
  intro m hit
  obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp hit
  have low := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨k,mem,rfl⟩ := List.mem_map.mp (same.mem_iff.mpr (List.mem_range.mpr low))
  obtain ⟨x,stored,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,atI⟩ := find stored
  obtain ⟨q,atM,eq⟩ := listed.2 i x atI k here
  cases Option.some.inj (read.symm.trans atM)
  rw [eq]
  exact (List.getElem?_eq_some_iff.mp atI).choose

private theorem Finite.along {h : graph.Graph} (same : h.nodes = g.nodes) {n}
    (old : Finite g n) : Finite h n := by
  induction old with
  | intro read _ ih => exact .intro (same ▸ read) ih

/-- The completed state is a view of the analyzed program. -/
theorem Covered.view (h : Covered l a b d g s) : View a.program g s b.facts := by
  have facts := h.facts
  have cov := h.covers
  have sized := h.toMeasured.toStamped.sized
  have stamp := Access.Placement.identity_stamp h.stamped
  have slots := Schedule.identity_storage h.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨nodes,rows,_,_⟩ := slots
  have members : g.members = a.program.members := stamp.members.trans facts.stable.members
  have count : g.bodies.val.length = a.program.bodies.val.length :=
    stamp.stable.fixed.length.trans facts.stable.fixed.length
  have levels : s.levels = b.scopes.levels := by rw [cov.frame]
  have wide := sized.count
  have platform := RustM3.Driver.platform
  exact {
    ground := cov.ground facts.ground
    held := facts.held
    nodes := nodes ▸ facts.nodes
    members := members
    count := count
    bodies := sized.arena.bodies
    terms := sized.arena.terms
    rows := sized.arena.rows
    small := by omega
    owners := by
      rw [← members,← count]
      exact owned sized.listed sized.once sized.walk
    declared := by
      intro x hit m mem
      obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp hit
      obtain ⟨i,rfl⟩ := Lowering.address
        ((List.getElem?_eq_some_iff.mp read).choose.trans_le g.bodies.property)
      obtain ⟨_,atM,_⟩ := sized.listed.2 i x read m mem
      rw [← members]
      exact (List.getElem?_eq_some_iff.mp atM).choose
    directive := facts.directive
    misses := facts.misses
    seats := by rw [levels]; exact facts.seats
    upward := by
      intro i low
      obtain ⟨k,up⟩ := facts.upward i low
      exact ⟨k,cov.upward up⟩
    finite := by
      intro i y x v one row two three n mem
      have same := congrArg (fun xs : List graph.Algorithm => xs[i.val]?) stamp.fields
      simp only [List.getElem?_map,two,Option.map_some] at same
      obtain ⟨z,read,eq⟩ := Option.map_eq_some_iff.mp same.symm
      have out := congrArg graph.Algorithm.output eq
      change z.output = x.output at out
      exact (facts.finite i y z v one row read (by rw [out,rows]; exact three) n mem).along
        nodes.symm }

private theorem spread {α : Type} (cost : α → Nat) (xs : List α) {n : Nat} (eq : xs.length = n) :
    ((List.range n).map fun i => (xs[i]?).elim 0 cost).sum = (xs.map cost).sum := by
  subst n
  congr 1
  apply List.ext_getElem
  · simp
  · intro i one two
    simp at one
    simp [List.getElem?_eq_getElem one]

private theorem split_sum (f k : Nat → Nat) (xs : List Nat) :
    (xs.map fun i => f i + k i).sum = (xs.map f).sum + (xs.map k).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

/-- All bodies together hold no more than the tables. -/
theorem Covered.shares (h : Covered l a b d g s) :
    shares g s (List.range a.program.bodies.val.length) < Usize.max := by
  have facts := h.facts
  have view := h.view
  have sized := h.toMeasured.toStamped.sized
  have levels : s.levels = b.scopes.levels := by rw [h.covers.frame]
  have few := few_arms h.input sized.stable
  have uses := facts.uses
  have walk : (g.bodies.val.map fun x : graph.Algorithm => x.properties.val.length).sum =
      g.members.val.length := by
    rw [← sized.walk,Admit.Walk.total]
    induction g.bodies.val with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.flatMap_cons,List.length_append]
  have parts : (g.bodies.val.map fun x : graph.Algorithm =>
      (x.properties.val.length + x.arms.val.length : Nat)).sum =
      g.members.val.length + arms g := by
    rw [← walk,arms]
    induction g.bodies.val with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      omega
  have eq : SourceScheduledChecks.shares g s (List.range a.program.bodies.val.length) =
      Ownership.total Ownership.occurrences b.scopes.levels.val + (g.members.val.length + arms g) := by
    unfold SourceScheduledChecks.shares share
    rw [split_sum,spread _ _ (by rw [levels]; exact facts.ground.levels),spread _ _ view.count,
      parts,levels]
    rfl
  have size := sized.arena.size
  have fits := view.nodes.length_le
  have wide := sized.count
  have platform := RustM3.Driver.platform
  unfold Host.Storage.cells at size
  omega

/-- The checks return on every completed state. -/
theorem judging : Judging := by
  intro l a b d g s h selected _
  have view := h.view
  obtain ⟨one,two⟩ := h.facts.imports
  have count := h.toMeasured.toStamped.toStood.facts.stable.fixed.length
  exact view.validated one (by rw [← count]; exact two) h.shares selected

end RustM4.Configured.SourceScheduledChecks
