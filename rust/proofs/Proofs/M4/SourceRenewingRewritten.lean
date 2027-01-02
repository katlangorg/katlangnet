import Proofs.M4.SourceRenewingPrepared
import Proofs.M4.SourceReplayingHandles
import Proofs.M4.SourceScheduledRewritingFalling

/-! The rewrite of an admitted program returns on 32 and on 64 bits. While its meter is clean, the
program that it leaves stays inside its tables. -/

namespace RustM4.Configured.SourceRenewing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceAdmission.SourceBranches SourceReplaying
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting
open SourceChoosing (Later Stored)
open Host.Storage (cells)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n b z : budget.Meter} {g h p : graph.Graph}
  {t u : overlay.Map} {c d : signature.Selection} {r e : rewrite.Rewrites}

/-! ## The detected program -/

/-- The number of records in a program. -/
private theorem cells_sum (g : graph.Graph) : cells g = g.bodies.val.length + g.levels.val.length +
    g.nodes.val.length + 2*g.rows.val.length + 2*g.patterns.val.length := rfl

/-- The detection of a clean settlement, with the counts of the program that it read. -/
private theorem detection (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    SourceScheduledRewriting.Ready a.program a.scopes s f ∧ Falls a.program ∧
      SourceScheduledRewriting.State (Source a.program s) a.program 268435456
        (a.program.rows.val.length + 205520896) t g 0 0 536870912 ∧ Named a.program 0 t ∧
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

/-- **A detected program is small.** -/
theorem source_detected_size (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    2 * cells g ≤ 2164260864 := by
  obtain ⟨base,_,moved,_,room,none⟩ := detection narrow few state clean
  have small := rows _ _ _ _ _ _ state.toSettled clean
  have units := base.counts.1
  unfold HostRules.nodeUnits at units
  have one := moved.left.nodes
  have two := moved.left.rows
  have three := moved.under.count
  have four : g.levels = a.program.levels := moved.under.stable.levels
  rw [cells_sum,four,none,List.length_nil]
  omega

/-! ## All selected bodies -/

/-- The pass, with the meter that it leaves. -/
private theorem prepares (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) (wider : Widened g h)
    (choose : Elected h c) (short : Concise h c) (listed : ∀ i ∈ c.system.order.val, i ∈ s.order.val)
    (limit : n.max_storage.val ≤ 16777216) (empty : rewrite.Rewrites.empty = .ok e) :
    ∃ p u z r, katlang_kernel.rewrite.prepared h t s f c n e = .ok (p,u,z,r) ∧ Renewed h t r p u ∧
      (z.failure = none → cells p ≤ cells h + 167772160) ∧
        (∀ x ∈ r.issues.val, ∀ i, reports.formation.fault_node x.problem = .ok i →
          ∃ v ∈ c.system.rows.val, i ∈ v.val) ∧ Later n z := by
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
  have reach : Reached {g with patterns := ps} s (fun i => i ∈ s.order.val) :=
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
      (by unfold Paid; omega) ⟨named.aligned,fun n hit => over.written (named.written n hit)⟩
      (by omega)))
  have state := last.state
  have under := state.under
  have same : p.patterns = ps := move.patterns
  have names : p.names = g.names := under.stable.names
  refine ⟨p,u,z,r,by unfold katlang_kernel.rewrite.prepared; exact done,⟨under.stable,under.nodes,
    under.rows,under.links,move.patterns,⟨?_,state.inside.chains,state.inside.bodies,
      state.inside.terms,state.inside.rows,state.inside.operands,?_⟩,state.placed.length,move.holds,
    fun y hit n eq => ?_,state.placed.targets,fun y hit q eq => ?_,move.named,note.lifted,
    note.applications.2,fun x hit => (note.issues x hit).1⟩,fun good => ?_,
    fun x hit => (note.issues x hit).2,later⟩
  · rw [same]
    exact handles.lists
  · intro v hit q mem
    rw [same] at hit
    have fine := handles.patterns v hit q mem
    refine ⟨?_,fine.2⟩
    have kind := fine.1
    revert kind
    cases q.kind <;> simp only [names,same] <;> exact id
  · obtain ⟨i,low,read⟩ := List.mem_iff_getElem.mp hit
    exact state.placed.origins i y (List.getElem?_eq_some_iff.mpr ⟨low,read⟩) n eq
  · rw [under.stable.members]
    exact state.placed.routes y hit q eq
  · have cost := last.size good
    have one := under.count
    have two : p.levels = g.levels := under.stable.levels
    have three := under.nodes.length_le
    have four := under.rows.length_le
    unfold extent at cost
    rw [cells_sum,cells_sum,same,two]
    dsimp only at one three four cost ⊢
    omega

/-- **The rewrite of all selected bodies returns for every meter.** -/
theorem source_planned_prepared (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) (wider : Widened g h)
    (choose : Elected h c) (short : Concise h c) (listed : ∀ i ∈ c.system.order.val, i ∈ s.order.val)
    (limit : n.max_storage.val ≤ 16777216) (empty : rewrite.Rewrites.empty = .ok e) :
    ∃ p u z r, katlang_kernel.rewrite.prepared h t s f c n e = .ok (p,u,z,r) ∧ Renewed h t r p u ∧
      (z.failure = none → cells p ≤ cells h + 167772160) ∧
        ∀ x ∈ r.issues.val, ∀ i, reports.formation.fault_node x.problem = .ok i →
          ∃ v ∈ c.system.rows.val, i ∈ v.val := by
  obtain ⟨p,u,z,r,run,ok,size,kept,_⟩ := prepares narrow few rows state clean wider choose short listed
    limit empty
  exact ⟨p,u,z,r,run,ok,size,kept⟩

/-! ## The whole step -/

private theorem empties : ∃ e, rewrite.Rewrites.empty = .ok e := by
  simp only [rewrite.Rewrites.empty,scope.Index.new,catalog.Table.new,catalog.Catalog.new,bind_ok]
  exact ⟨_,rfl⟩

private theorem untouched (g : graph.Graph) (new : rewrite.Rewrites.empty = .ok e) :
    e.issues.val = [] :=
  List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (blank_noted (p := g) new).issues.1)

private theorem unchanged (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) (wider : Widened g h)
    (new : rewrite.Rewrites.empty = .ok e) : Renewed h t e h t := by
  have old := detected_of narrow few state clean
  have handles := wider.handles (source_detected_handles narrow few state clean)
  obtain ⟨ps,rfl⟩ : ∃ ps, h = {g with patterns := ps} := ⟨_,wider.program⟩
  have note := blank_noted (p := {g with patterns := ps}) new
  exact ⟨.refl _,List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,rfl,handles,old.places,
    fun i x read => ⟨x,read,rfl,rfl⟩,fun y hit n eq => ⟨y,hit,eq⟩,old.targets,old.routes,rfl,
    note.lifted.aligned,note.applications.2,note.issues.2⟩

/-- The whole step, with everything that the later theorems read. -/
private theorem applies (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom) (elect : Electing)
    (enough : Sufficing) (state : Decided l a s f k m g t h c n) :
    ∃ r p u z, katlang_kernel.rewrite.apply h t s f c n = .ok (r,p,u,z) ∧ Later n z ∧
      (m.failure = none → Renewed h t r p u ∧ (z.failure = none → cells p ≤ cells h + 167772160) ∧
        ∀ x ∈ r.issues.val, c.finished = true ∧
          ∀ i, reports.formation.fault_node x.problem = .ok i → ∃ v ∈ c.system.rows.val, i ∈ v.val) := by
  obtain ⟨e,new⟩ := empties
  have idle : m.failure = none → Renewed h t e h t ∧
      (n.failure = none → cells h ≤ cells h + 167772160) ∧ ∀ x ∈ e.issues.val, c.finished = true ∧
        ∀ i, reports.formation.fault_node x.problem = .ok i → ∃ v ∈ c.system.rows.val, i ∈ v.val :=
    fun clean => ⟨unchanged narrow few state.toMapped clean
      (elect.widened _ _ _ _ _ _ _ _ _ _ _ state clean) new,fun _ => Nat.le_add_right _ _,
      fun x hit => by rw [untouched h new] at hit; cases hit⟩
  unfold katlang_kernel.rewrite.apply
  rw [new,bind_ok]
  split
  · rename_i finished
    have clean : m.failure = none := by
      by_contra stop
      rw [(enough.skipped _ _ _ _ _ _ _ _ _ _ _ state stop).2.2] at finished
      cases finished
    obtain ⟨b,ask,_⟩ := finishes (refused_ends c 0#usize)
    rw [ask,bind_ok]
    cases b with
    | true => exact ⟨e,h,t,n,rfl,.refl n,idle⟩
    | false =>
      obtain ⟨p,u,z,r,run,ok,size,kept,later⟩ := prepares narrow few rows state.toMapped clean
        (elect.widened _ _ _ _ _ _ _ _ _ _ _ state clean)
        (elect.elected _ _ _ _ _ _ _ _ _ _ _ state finished)
        (enough.concise _ _ _ _ _ _ _ _ _ _ _ state finished)
        (elect.ordered _ _ _ _ _ _ _ _ _ _ _ state finished)
        (enough.limit _ _ _ _ _ _ _ _ _ _ _ state clean) new
      simp only [run,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
      exact ⟨_,p,u,z,rfl,later,fun _ => ⟨⟨ok.stable,ok.nodes,ok.rows,ok.links,ok.patterns,ok.handles,
        ok.places,ok.kept,ok.origins,ok.targets,ok.routes,ok.named,ok.lifted,ok.applications,
        ok.issues⟩,size,fun x hit => ⟨finished,kept x hit⟩⟩⟩
  · exact ⟨e,h,t,n,rfl,.refl n,idle⟩

/-- **Every metered rewrite returns**, for every meter and on both address widths. -/
theorem source_planned_rewriting (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom)
    (elect : Electing) (enough : Sufficing) (state : Decided l a s f k m g t h c n) :
    ∃ r p u z, katlang_kernel.rewrite.apply h t s f c n = .ok (r,p,u,z) := by
  obtain ⟨r,p,u,z,run,_⟩ := applies narrow few rows elect enough state
  exact ⟨r,p,u,z,run⟩

/-- **A metered rewrite keeps the limits of its meter** and an earlier failure. -/
theorem source_planned_later (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom)
    (elect : Electing) (enough : Sufficing) (state : Decided l a s f k m g t h c n)
    (run : katlang_kernel.rewrite.apply h t s f c n = .ok (r,p,u,z)) : Later n z := by
  obtain ⟨_,_,_,_,again,later,_⟩ := applies narrow few rows elect enough state
  cases Result.ok_injective (again.symm.trans run)
  exact later

/-- **What a metered rewrite leaves behind**, complete or stopped. -/
theorem source_planned_state (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom)
    (elect : Electing) (enough : Sufficing) (state : Decided l a s f k m g t h c n)
    (run : katlang_kernel.rewrite.apply h t s f c n = .ok (r,p,u,z)) (clean : m.failure = none) :
    Renewed h t r p u := by
  obtain ⟨_,_,_,_,again,_,ok⟩ := applies narrow few rows elect enough state
  cases Result.ok_injective (again.symm.trans run)
  exact (ok clean).1

/-- **A metered rewrite within its limits leaves a program with spare capacity.** -/
theorem source_planned_arena (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom)
    (elect : Electing) (enough : Sufficing) (state : Decided l a s f k m g t h c n)
    (run : katlang_kernel.rewrite.apply h t s f c n = .ok (r,p,u,z)) (clean : z.failure = none) :
    Schedule.Arena p := by
  obtain ⟨_,_,_,_,again,later,ok⟩ := applies narrow few rows elect enough state
  cases Result.ok_injective (again.symm.trans run)
  have good := later.clean clean
  have first : m.failure = none := by
    by_contra stop
    rw [(enough.skipped _ _ _ _ _ _ _ _ _ _ _ state stop).2.1] at good
    exact stop good
  obtain ⟨left,size,_⟩ := ok first
  refine left.handles.arena ?_
  have one := size clean
  have two := source_detected_size narrow few rows state.toMapped first
  have three := enough.few _ _ _ _ _ _ _ _ _ _ _ state good
  have large := RustM3.Driver.platform
  have wider := elect.widened _ _ _ _ _ _ _ _ _ _ _ state first
  have four : cells h ≤ cells g + 2 * h.patterns.val.length := by
    rw [wider.program,cells_sum,cells_sum]
    dsimp only
    omega
  omega

/-! ## What the reports read -/

/-- The reports can read the program and the places that a rewrite of `h` leaves. -/
private theorem reprints (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) (wider : Widened g h)
    (made : Renewed h t r p u) (kept : ∀ x ∈ r.issues.val, ∀ i,
      reports.formation.fault_node x.problem = .ok i → ∃ k, SourceChoosing.Tree h t
        (SourceSettling.Placed s) k i) : Reprinted a h t r p u := by
  have old := detected_of narrow few state clean
  have ground := (ready narrow few state.toSettled clean).known.ground
  have wrote : ∀ n, SourceSettling.Placed s n → SourceScheduledSettlement.Written a.program n :=
    fun n ⟨l,hit,mem⟩ => ground.occurrences l hit n mem
  obtain ⟨ps,rfl⟩ : ∃ ps, h = {g with patterns := ps} := ⟨_,wider.program⟩
  have join : Access.Placement.Stable g {g with patterns := ps} := ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨(old.stable.trans join).trans made.stable,⟨old.nodes,old.rows,old.links,
    old.patterns.trans wider.patterns⟩,made.nodes,made.rows,made.links,by rw [made.patterns],
    made.handles,old.places,made.places,made.kept,fun y hit n eq => ?_,made.targets,made.routes,
    made.issues,fun x hit n y i node read eq => ?_⟩
  · obtain ⟨x,mem,same⟩ := made.origins y hit n eq
    obtain ⟨i,low,read⟩ := List.mem_iff_getElem.mp mem
    rcases old.origins i x (List.getElem?_eq_some_iff.mpr ⟨low,read⟩) n same with ⟨at_,few⟩ | place
    · omega
    · exact (wrote n place).low
  · obtain ⟨_,tree⟩ := kept x hit n node
    obtain ⟨_,q,place,known⟩ := tree.kept
    obtain ⟨y',again,same,_⟩ := made.kept n.val q place
    cases Option.some.inj (again.symm.trans read)
    exact wrote i (known i (same.symm.trans eq))

/-- **What the reports read after a metered rewrite.** -/
theorem source_planned_prints (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom)
    (elect : Electing) (enough : Sufficing) (state : Decided l a s f k m g t h c n)
    (run : katlang_kernel.rewrite.apply h t s f c n = .ok (r,p,u,z)) (clean : m.failure = none) :
    Reprinted a h t r p u := by
  obtain ⟨_,_,_,_,again,_,ok⟩ := applies narrow few rows elect enough state
  cases Result.ok_injective (again.symm.trans run)
  obtain ⟨made,_,kept⟩ := ok clean
  refine reprints narrow few state.toMapped clean (elect.widened _ _ _ _ _ _ _ _ _ _ _ state clean) made
    fun x hit i node => ?_
  obtain ⟨finished,which⟩ := kept x hit
  obtain ⟨v,mem,here⟩ := which i node
  exact enough.visited _ _ _ _ _ _ _ _ _ _ _ state finished v mem i here

/-- **The rewrite after the recovery of an interrupted selection.** -/
theorem source_planned_resumes (narrow : NarrowRoom) (few : FallbackRoom) (rows : RowRoom)
    (revive : Reviving) (state : Decided l a s f k m g t h c n) (cut : c.interrupted ≠ none)
    (fresh : budget.Meter.apart n = .ok b)
    (again : katlang_kernel.signature.prepare_rewrite h s f t c b = .ok (p,d,z)) (clean : z.failure = none)
    (empty : rewrite.Rewrites.empty = .ok e) :
    ∃ q w y r, katlang_kernel.rewrite.prepared p t s f d z e = .ok (q,w,y,r) ∧ Reprinted a p t r q w := by
  obtain ⟨good,wider,choose,short,limit,listed,visited⟩ :=
    revive _ _ _ _ _ _ _ _ _ _ _ state cut b fresh p d z again clean
  obtain ⟨q,w,y,r,run,made,_,kept⟩ := source_planned_prepared narrow few rows state.toMapped good wider
    choose short listed limit empty
  refine ⟨q,w,y,r,run,reprints narrow few state.toMapped good wider made fun x hit i node => ?_⟩
  obtain ⟨v,mem,here⟩ := kept x hit i node
  exact visited v mem i here

end RustM4.Configured.SourceRenewing
