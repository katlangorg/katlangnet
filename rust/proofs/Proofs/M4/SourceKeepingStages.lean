import Proofs.M4.SourceKeepingStates
import Proofs.M4.SourceSettlingStanding

/-! The stages of a resolution with the generated functions. A clean meter at the end was clean after
the settlement, and the rewrite leaves a program with at most 1518338048 cells. Its receiver chains
end. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceAdmission.SourceBranches SourceReplaying
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting
open SourceRenewing (Steady blank_booked prepared_runs source_detected_size source_planned_state
  source_planned_arena left)
open SourceChoosing (Later)
open Host.Storage (cells)

variable {l : Loaded} {a b : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n z : budget.Meter} {g h p : graph.Graph}
  {t u : overlay.Map} {c : signature.Selection} {r e : rewrite.Rewrites} {v w : reports.Reports}

/-- The number of records in a program. -/
private theorem cells_sum (g : graph.Graph) : cells g = g.bodies.val.length + g.levels.val.length +
    g.nodes.val.length + 2*g.rows.val.length + 2*g.patterns.val.length := rfl

/-- The detection of a clean settlement, with the counts of the program that it read. -/
private theorem detection (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    SourceScheduledRewriting.Ready a.program a.scopes s f ∧ Falls a.program ∧
      SourceScheduledRewriting.State (Source a.program s) a.program 268435456
        (a.program.rows.val.length + 205520896) t g 0 0 536870912 ∧
      SourceScheduledRewriting.Named a.program 0 t ∧
      g.patterns.val.length ≤ a.program.patterns.val.length + a.program.bodies.val.length ∧
        a.program.levels.val = [] := by
  have base := ready narrow few state.toSettled clean
  obtain ⟨settled,x,extend,detect,_⟩ := state
  obtain ⟨input,⟨old,start⟩,_⟩ := settled
  have falls : Falls a.program := (opened start).1 ▸ input_falls input
  have none : a.program.levels.val = [] := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,load,_⟩ := input
    exact (opened start).1 ▸ (SourceImage.PropertyOwners.acquired load).1
  obtain ⟨⟨u0,g0⟩,run,moved,named,lists⟩ := finishes (base.detects (N := Usize.max + 1)
    (blank_map input start) extend fun _ _ n o _ => Nat.lt_succ_of_le (by scalar_tac))
  cases Result.ok_injective (run.symm.trans (detect clean))
  have := lists.room
  exact ⟨base,falls,moved,named,by omega,none⟩

/-- The pass over all selected bodies returns. Its receiver chains end, and it is small while its meter is clean. -/
private theorem prepares (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) (wider : Widened g h)
    (choose : Elected h c) (short : Concise h c) (listed : ∀ i ∈ c.system.order.val, i ∈ s.order.val)
    (limit : n.max_storage.val ≤ 16777216) (empty : rewrite.Rewrites.empty = .ok e) :
    ∃ p u z r, katlang_kernel.rewrite.prepared h t s f c n e = .ok (p,u,z,r) ∧ Falls p ∧ Later n z ∧
      (z.failure = none → cells p ≤ cells h + 167772160) := by
  obtain ⟨base,falls,moved,named,_⟩ := detection narrow few state clean
  have small := rows _ _ _ _ _ _ state.toSettled clean
  have handles := wider.handles (source_detected_handles narrow few state clean)
  have walks := (SourceSettling.source_detected_lists narrow few state clean).1
  have fallen := moved.falls base.inside falls
  have first := base.reaches moved.under
  have large := RustM3.Driver.platform
  have finite : ∀ v ∈ h.patterns.val, ∃ ys, Patterns.Expansion h v.val ys := fun v hit => by
    obtain ⟨ys,full,_⟩ := wider.finite v hit
    exact ⟨ys,full⟩
  obtain ⟨ps,rfl⟩ : ∃ ps, h = {g with patterns := ps} := ⟨_,wider.program⟩
  have join : Under g {g with patterns := ps} :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,wider.patterns⟩
  have over := moved.under.trans join
  have inside : Inside {g with patterns := ps} :=
    ⟨handles.bodies,handles.terms,handles.rows,handles.operands,handles.chains⟩
  have reach : SourceRenewing.Reached {g with patterns := ps} s (fun i => i ∈ s.order.val) :=
    ⟨base.reaches over,fun i hit l read => by
      have low := first.signed i hit l read
      obtain ⟨ys,full,few⟩ := walks _ (List.getElem_mem low)
      exact ⟨_,ys,(List.prefix_iff_getElem?.mp wider.patterns _ low),
        SourceSettling.expansion_kept wider.patterns full,by omega⟩⟩
  have members : g.members = a.program.members := moved.under.stable.members
  have E := distinct_sum c.system.rows.val (fun v => v.val.length) choose.once
    (fun i hit => choose.rows ▸ choose.order i hit) (picked c) (by
      intro i _ v read
      unfold picked
      rw [read])
  have N := base.turns choose.once listed
  have total := choose.total
  have nodes := moved.left.nodes
  have wrote := moved.left.rows
  have links := moved.left.links
  generalize sum : (c.system.order.val.map (picked c)).sum = E' at E
  generalize count : (c.system.order.val.map (SourceScheduledRewriting.entered s)).sum +
    c.system.order.val.length = N' at N
  have each : E' ≤ 536870912 := E.trans total
  have stored : left n ≤ 16777216 := by unfold left; omega
  have tall : ∀ v ∈ g.rows.val, v.val.length ≤ 339738624 := fun v hit => by
    have := moved.left.wide v hit
    omega
  have start : Steady (fun _ o => ∀ n, o = .Written n → ∃ x ∈ t.places.val, x.origin = .Written n)
      {g with patterns := ps} t {g with patterns := ps} n N' (0 + E') := by
    refine ⟨⟨.refl _,inside,⟨moved.placed.length,fun i p read n eq =>
        ⟨p,List.mem_of_getElem? read,eq⟩,moved.placed.targets,fun p hit q eq => ?_⟩,
      ⟨?_,?_,?_,⟨large,large⟩,fun v hit => ?_⟩,fun j e high read => ?_⟩,fun _ => ?_,
      fun _ => ⟨339738624,⟨?_,tall⟩,by omega⟩⟩
    · exact members ▸ moved.placed.routes p hit q eq
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · have := tall v hit
      omega
    · rw [List.getElem?_eq_none high] at read
      cases read
    · omega
    · dsimp only
      omega
  obtain ⟨blank,zero⟩ := blank_booked (K := fun i => ∃ v ∈ c.system.rows.val, i ∈ v.val)
    (p := {g with patterns := ps}) empty
  obtain ⟨⟨p,u,z,r⟩,done,note,later,last,move⟩ := finishes (via (P := fun it => Rest it _)
    (iter_runs c.system.order) (fun it pending => prepared_runs
      (K := fun i => ∃ v ∈ c.system.rows.val, i ∈ v.val)
      (Q := fun _ o => ∀ n, o = .Written n → ∃ x ∈ t.places.val, x.origin = .Written n) (P := 16777216)
      ⟨fun _ _ _ eq => by (cases eq),fun _ _ eq => by (cases eq),fun _ _ _ eq => by (cases eq),
        fun _ _ _ q => q⟩ base.known over reach finite (fun v hit p mem a eq => by
          have := (handles.patterns v hit p mem).1
          rw [eq] at this
          exact this) choose (.of finite choose short) inside (by
            change g.nodes.val.length + g.rows.val.length ≤ _
            omega) fallen le_rfl (fun v hit n mem => ⟨v,hit,mem⟩)
      (fun i hit l read r mem => over.count ▸
        (written_holders (base.written i hit l read) base.edges.members r mem))
      c.system.order.val it {g with patterns := ps} t e n 0 E' N' pending
      (fun i hit => ⟨listed i hit,choose.order i hit⟩) sum count rfl start blank
      (by unfold SourceRenewing.Paid; omega) ⟨named.aligned,fun n hit => over.written (named.written n hit)⟩
      (by omega)))
  have state := last.state
  have under := state.under
  have same : p.patterns = ps := move.patterns
  refine ⟨p,u,z,r,by unfold katlang_kernel.rewrite.prepared; exact done,state.falls inside fallen,later,
    fun good => ?_⟩
  have cost := last.size good
  have one := under.count
  have two : p.levels = g.levels := under.stable.levels
  have three := under.nodes.length_le
  have four := under.rows.length_le
  unfold SourceRenewing.extent at cost
  rw [cells_sum,cells_sum,same,two]
  dsimp only at one three four cost ⊢
  omega

/-- A clean meter at the end was clean after the settlement. -/
private theorem Solved.fine (q : Assured) (state : Solved l a b k m g t h c n v w)
    (clean : b.meter.failure = none) : m.failure = none := by
  by_contra stop
  obtain ⟨_,same,idle⟩ := (source_choice_suffices q).skipped _ _ _ _ _ _ _ _ _ _ _ state.chosen stop
  have run := state.rewrote
  unfold katlang_kernel.rewrite.apply at run
  obtain ⟨_,_,last⟩ := returned run
  rw [idle] at last
  have eq : n = b.meter := congrArg (fun p => p.2.2.2) (Result.ok_injective last)
  exact stop (by rw [← same,eq]; exact clean)

private theorem Solved.rewritten (q : Assured) (rows : RowRoom)
    (state : Solved l a b k m g t h c n v w) (fine : m.failure = none) :
    Falls b.program ∧ Later n b.meter ∧
      (b.meter.failure = none → cells b.program ≤ cells h + 167772160) := by
  have elect := source_choice_elects q
  have enough := source_choice_suffices q
  have wider := elect.widened _ _ _ _ _ _ _ _ _ _ _ state.chosen fine
  have same : Falls h := by
    obtain ⟨rank,down⟩ := SourceSettling.detected_falls q.narrow q.few state.chosen.toMapped fine
    exact ⟨rank,fun i e q o w z read => down i e q o w z (by rw [wider.program] at read; exact read)⟩
  have idle (eq : (h,n) = (b.program,b.meter)) : Falls b.program ∧ Later n b.meter ∧
      (b.meter.failure = none → cells b.program ≤ cells h + 167772160) := by
    obtain ⟨one,two⟩ := Prod.mk.inj eq
    rw [← one,← two]
    exact ⟨same,.refl n,fun _ => Nat.le_add_right _ _⟩
  have run := state.rewrote
  unfold katlang_kernel.rewrite.apply at run
  obtain ⟨e,new,last⟩ := returned run
  split at last
  · rename_i finished
    obtain ⟨d,_,last⟩ := returned last
    cases d with
    | true => exact idle (congrArg (fun p => (p.2.1,p.2.2.2)) (Result.ok_injective last))
    | false =>
      obtain ⟨p,u,z,r,go,falls,later,size⟩ := prepares q.narrow q.few rows state.chosen.toMapped fine
        wider (elect.elected _ _ _ _ _ _ _ _ _ _ _ state.chosen finished)
        (enough.concise _ _ _ _ _ _ _ _ _ _ _ state.chosen finished)
        (elect.ordered _ _ _ _ _ _ _ _ _ _ _ state.chosen finished)
        (enough.limit _ _ _ _ _ _ _ _ _ _ _ state.chosen fine) new
      simp only [go,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at last
      have one : p = b.program := congrArg (fun p => p.2.1) (Result.ok_injective last)
      have two : z = b.meter := congrArg (fun p => p.2.2.2) (Result.ok_injective last)
      rw [← one,← two]
      exact ⟨falls,later,size⟩
  · exact idle (congrArg (fun p => (p.2.1,p.2.2.2)) (Result.ok_injective last))

/-- All stages of a metered resolution within its limits. -/
structure Reached (l : Loaded) (a b : Analysis) (k : «structure».solve.Layers) (m : budget.Meter)
    (g : graph.Graph) (t : overlay.Map) (h : graph.Graph) (c : signature.Selection)
    (n : budget.Meter) (e o : reports.Reports) : Prop extends Solved l a b k m g t h c n e o where
  fine : m.failure = none
  paid : n.failure = none
  firm : SourceSettling.Firm a b.scopes b.facts
  found : SourceScheduledRewriting.Detected a b.scopes g t
  more : SourceReplaying.Widened g h
  done : Renewed h t b.rewrites b.program b.map
  arena : Schedule.Arena b.program
  falls : Falls b.program
  few : h.patterns.val.length ≤ 134217728
  small : cells b.program ≤ 1518338048
  stable : Access.Placement.Stable a.program b.program
  nodes : a.program.nodes.val <+: b.program.nodes.val
  rows : a.program.rows.val <+: b.program.rows.val
  links : a.program.links.val <+: b.program.links.val
  patterns : a.program.patterns.val <+: b.program.patterns.val

/-- Every metered resolution within its limits has these stages. -/
theorem reached (q : Assured) (rows : RowRoom) (state : Stood l a b) :
    ∃ k m g t h c n e o, Reached l a b k m g t h c n e o := by
  obtain ⟨⟨k,m,g,t,h,c,n,e,o,solved⟩,clean⟩ := state
  have fine := solved.fine q clean
  have elect := source_choice_elects q
  have enough := source_choice_suffices q
  have found := detected_of q.narrow q.few solved.chosen.toMapped fine
  have more := elect.widened _ _ _ _ _ _ _ _ _ _ _ solved.chosen fine
  have done := source_planned_state q.narrow q.few rows elect enough solved.chosen solved.rewrote fine
  obtain ⟨falls,later,size⟩ := solved.rewritten q rows fine
  have paid := later.clean clean
  have few := enough.few _ _ _ _ _ _ _ _ _ _ _ solved.chosen paid
  have size := size clean
  have base := source_detected_size q.narrow q.few rows solved.chosen.toMapped fine
  have same := more.program
  have grown : cells h ≤ cells g + 2 * h.patterns.val.length := by
    rw [same,cells_sum,cells_sum]
    dsimp only
    omega
  have stable : Access.Placement.Stable g h := by
    rw [same]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have nodes : h.nodes = g.nodes := by rw [same]
  have wrote : h.rows = g.rows := by rw [same]
  have links : h.links = g.links := by rw [same]
  exact ⟨k,m,g,t,h,c,n,e,o,{solved with
    fine, paid, found, more, done, falls, few
    firm := SourceSettling.source_settled_facts q.narrow q.few solved.chosen.toSettled fine
    arena := source_planned_arena q.narrow q.few rows elect enough solved.chosen solved.rewrote clean
    small := by omega
    stable := found.stable.trans (stable.trans done.stable)
    nodes := found.nodes.trans (nodes ▸ done.nodes)
    rows := found.rows.trans (wrote ▸ done.rows)
    links := found.links.trans (links ▸ done.links)
    patterns := found.patterns.trans (done.patterns ▸ more.patterns)}⟩

/-- **Every chain of plain receivers ends in a resolved program.** -/
theorem source_kept_ends (q : Assured) (rows : RowRoom) (state : Stood l a b) :
    SourceScheduledReadings.Ending b.program := by
  obtain ⟨_,_,_,_,_,_,_,_,_,done⟩ := reached q rows state
  intro x hit t w kind
  have low := (done.arena.bodies x hit).2.2.2.2.1
  rw [kind] at low
  exact SourceSettling.falls_finite done.falls done.arena.terms low

end RustM4.Configured.SourceKeeping
