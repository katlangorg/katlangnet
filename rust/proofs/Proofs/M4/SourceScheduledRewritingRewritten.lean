import Proofs.M4.SourceScheduledRewritingPrepared
import Proofs.M4.SourceScheduledRewritingFalling

/-! The rewrite of an admitted program returns on 64 bit, and what it leaves
behind stays inside its tables. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceAdmission.SourceBranches SourceScheduledSettlement SourceScheduledResolution
open Host.Storage (cells TermAddress)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n : budget.Meter} {b g h : graph.Graph} {t : overlay.Map}
  {c : signature.Selection}

/-- Every chain of plain receivers in an admitted program ends. -/
theorem input_falls (input : Schedule.Input l) : Falls l.program := by
  obtain ⟨rank,down⟩ := input_chained Expansion.ParserJobs.source_parser_actions input
  exact ⟨rank,fun i e q w o z read dot => (down i e q w o z read dot).2⟩

/-- The rewrite of all selected bodies returns for every meter. -/
theorem prepared_of (wide : Usize.max ≠ 4294967295)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) (more : Extended g h)
    (choice : Elected h c) (listed : ∀ i ∈ c.system.order.val, i ∈ s.order.val) (n : budget.Meter)
    (e : rewrite.Rewrites) (new : rewrite.Rewrites.empty = .ok e) :
    ∃ p u z r, rewrite.prepared h t s f c n e = .ok (p,u,z,r) ∧ Applied h t r p u := by
  have big := wide_max wide
  have base := ready (narrow_room wide) (fallback_room wide) state.toSettled clean
  obtain ⟨settled,x,extend,detect,_⟩ := state
  obtain ⟨input,⟨old,start⟩,_⟩ := settled
  have falls : Falls a.program := (opened start).1 ▸ input_falls input
  have call := detect clean
  have blank := blank_map input start
  obtain ⟨⟨u0,g0⟩,run,moved,named,lists⟩ := finishes (base.detects (N := Usize.max + 1) blank extend
    fun _ _ n o _ => Nat.lt_succ_of_le (by scalar_tac))
  cases Result.ok_injective (run.symm.trans call)
  have fallen := moved.falls base.inside falls
  obtain ⟨ps,rfl⟩ : ∃ ps, h = {g with patterns := ps} := ⟨_,more.program⟩
  have join : Under g {g with patterns := ps} :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,more.patterns⟩
  have over := moved.under.trans join
  have inside : Inside {g with patterns := ps} := ⟨more.arena.bodies,more.arena.terms,
    more.arena.rows,more.arena.operands,more.arena.chains⟩
  have readable : Readable {g with patterns := ps} := ⟨more.finite,fun v hit p mem a eq => by
    have := (more.arena.patterns v hit p mem).1
    rw [eq] at this
    exact this⟩
  have members : g.members = a.program.members := moved.under.stable.members
  have E := distinct_sum c.system.rows.val (fun v => v.val.length) choice.once
    (fun i hit => choice.rows ▸ choice.order i hit) (picked c) (by
      intro i _ v read
      unfold picked
      rw [read])
  have N := base.turns choice.once listed
  have total := choice.total
  have nodes := moved.left.nodes
  have rows := moved.left.rows
  have links := moved.left.links
  generalize sum : (c.system.order.val.map (picked c)).sum = E' at E
  generalize count : (c.system.order.val.map (entered s)).sum + c.system.order.val.length = N' at N
  have each : E' ≤ 536870912 := E.trans total
  have ids : c.system.order.val.length ≤ 33554432 := by omega
  have cost1 : E' * nodesEach ≤ 536870912 * nodesEach := Nat.mul_le_mul_right _ each
  have cost2 : E' * rowsEach ≤ 536870912 * rowsEach := Nat.mul_le_mul_right _ each
  have cost3 : E' * entriesEach ≤ 536870912 * entriesEach := Nat.mul_le_mul_right _ each
  have one : 536870912 * nodesEach = 864691132750102528 := by decide
  have two : 536870912 * rowsEach = 1152921508901814272 := by decide
  have three : 536870912 * entriesEach = 288230384741646336 := by decide
  rw [one] at cost1
  rw [two] at cost2
  rw [three] at cost3
  have start : State (fun _ o => ∀ n, o = .Written n → ∃ x ∈ t.places.val, x.origin = .Written n)
      {g with patterns := ps} (g.nodes.val.length + E' * nodesEach)
      (a.program.rows.val.length + 205520896 + (E' * rowsEach + 2 * N')) t {g with patterns := ps}
      (0 + E' * nodesEach) (0 + E' * rowsEach + 2 * N') (0 + E') := by
    have slots := base.edges.room.slots
    have cell : cells a.program = a.program.bodies.val.length + a.program.levels.val.length +
      a.program.nodes.val.length + 2*a.program.rows.val.length +
        2*a.program.patterns.val.length := rfl
    have stock := base.stock.1
    refine ⟨.refl _,inside,⟨moved.placed.length,fun i p read n eq =>
        ⟨p,List.mem_of_getElem? read,eq⟩,moved.placed.targets,fun p hit q eq => ?_⟩,
      ⟨?_,?_,?_,⟨?_,?_⟩,fun v hit => ?_⟩,fun j e high read => ?_⟩
    · exact members ▸ moved.placed.routes p hit q eq
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · omega
    · omega
    · have := moved.left.wide v hit
      omega
    · rw [List.getElem?_eq_none high] at read
      cases read
  obtain ⟨⟨p,u,z,r⟩,done,note,last,move⟩ := finishes (via (P := fun it => Rest it _) (iter_runs c.system.order)
    (fun it pending => prepared_runs
      (Q := fun _ o => ∀ n, o = .Written n → ∃ x ∈ t.places.val, x.origin = .Written n)
      ⟨fun _ _ _ eq => by (cases eq),fun _ _ eq => by (cases eq),fun _ _ _ eq => by (cases eq),
        fun _ _ _ q => q⟩ base.known over (base.reaches over) readable choice inside
      (moved.falls base.inside falls) (by omega)
      (fun i hit l read r mem => over.count ▸
        (written_holders (base.written i hit l read) base.edges.members r mem))
      c.system.order.val it {g with patterns := ps} t e n 0 E' N' pending
      (fun i hit => ⟨listed i hit,choice.order i hit⟩) sum count rfl start (blank_noted new)
      ⟨named.aligned,fun n hit => over.written (named.written n hit)⟩ (by omega)))
  have under := last.under
  have same : p.patterns = ps := move.patterns
  have names : p.names = g.names := under.stable.names
  refine ⟨p,u,z,r,by unfold rewrite.prepared; exact done,under.stable,under.nodes,under.rows,
    under.links,move.patterns,⟨?_,?_,last.inside.chains,last.inside.bodies,last.inside.terms,
      last.inside.rows,last.inside.operands,?_⟩,last.placed.length,move.holds,fun y hit n eq => ?_,
    last.placed.targets,fun y hit q eq => ?_,move.named,note.lifted.aligned,note.applications.2,
    note.issues.2⟩
  · have one : cells a.program = a.program.bodies.val.length + a.program.levels.val.length +
      a.program.nodes.val.length + 2*a.program.rows.val.length +
        2*a.program.patterns.val.length := rfl
    have two : cells p = p.bodies.val.length + p.levels.val.length + p.nodes.val.length +
      2*p.rows.val.length + 2*p.patterns.val.length := rfl
    have three := (over.trans under).count
    have four : p.levels = a.program.levels := (over.trans under).stable.levels
    have five := more.few
    have six := lists.room
    have seven := last.left.nodes
    have eight := last.left.rows
    have stock := base.stock.1
    have units := base.counts.1
    unfold HostRules.nodeUnits at units
    rw [four,same] at two
    dsimp only at five
    omega
  · rw [same]
    exact more.arena.lists
  · intro v hit q mem
    rw [same] at hit
    have fine := more.arena.patterns v hit q mem
    refine ⟨?_,fine.2⟩
    have kind := fine.1
    revert kind
    cases q.kind <;> simp only [names,same] <;> exact id
  · obtain ⟨i,low,read⟩ := List.mem_iff_getElem.mp hit
    exact last.placed.origins i y (List.getElem?_eq_some_iff.mpr ⟨low,read⟩) n eq
  · rw [under.stable.members]
    exact last.placed.routes y hit q eq

/-! ## The whole step -/

private theorem idle_start {old root} (run : katlang_kernel.begin l = .ok (a,old,root)) :
    a.selection.finished = false := by
  rw [katlang_kernel.begin] at run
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
  rfl

/-- A failed meter leaves the selection unfinished. -/
private theorem stopped_choice (state : Schedule.Chosen l a s f k m g t h c n)
    (stop : m.failure ≠ none) : c.finished = false := by
  obtain ⟨⟨⟨_,⟨old,start⟩,_⟩,_⟩,run,skip⟩ := state
  by_cases clear : a.structural = none
  · have call := run clear
    unfold signature.complete at call
    obtain ⟨v,make,call⟩ := returned call
    have idle : v.finished = false := by
      unfold signature.Selection.reopen at make
      obtain ⟨_,_,make⟩ := returned make
      obtain ⟨_,_,make⟩ := returned make
      cases Result.ok_injective make
      rfl
    split at call
    · obtain ⟨x,failed⟩ := Option.ne_none_iff_exists'.mp stop
      simp only [failed,core.option.Option.is_some,Option.isSome_some,↓reduceIte] at call
      cases Result.ok_injective call
      exact idle
    · cases Result.ok_injective call
      exact idle
  · rw [(skip clear).2.1]
    exact idle_start start

private theorem unchanged {e : rewrite.Rewrites} (old : Detected a s g t) (more : Extended g h)
    (new : rewrite.Rewrites.empty = .ok e) : Applied h t e h t := by
  obtain ⟨ps,rfl⟩ : ∃ ps, h = {g with patterns := ps} := ⟨_,more.program⟩
  have note := blank_noted (p := {g with patterns := ps}) new
  exact ⟨.refl _,List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,rfl,more.arena,old.places,
    fun i x read => ⟨x,read,rfl,rfl⟩,fun y hit n eq => ⟨y,hit,eq⟩,old.targets,old.routes,rfl,
    note.lifted.aligned,note.applications.2,note.issues.2⟩

private theorem apply_of (wide : Usize.max ≠ 4294967295) (elect : Elections)
    (state : Schedule.Chosen l a s f k m g t h c n) :
    ∃ r p u z, rewrite.apply h t s f c n = .ok (r,p,u,z) ∧
      (m.failure = none → Applied h t r p u) := by
  obtain ⟨e,new⟩ : ∃ e, rewrite.Rewrites.empty = .ok e := by
    simp only [rewrite.Rewrites.empty,scope.Index.new,catalog.Table.new,catalog.Catalog.new,bind_ok]
    exact ⟨_,rfl⟩
  have same : m.failure = none → Applied h t e h t := fun clean =>
    unchanged (detected_of (narrow_room wide) (fallback_room wide) state.toMapped clean)
      (elect.extended _ _ _ _ _ _ _ _ _ _ _ state clean) new
  unfold rewrite.apply
  rw [new,bind_ok]
  split
  · rename_i finished
    have clean : m.failure = none := by
      by_contra stop
      rw [stopped_choice state stop] at finished
      cases finished
    obtain ⟨b,ask,_⟩ := finishes (refused_ends c 0#usize)
    rw [ask,bind_ok]
    cases b with
    | true => exact ⟨e,h,t,n,rfl,same⟩
    | false =>
      obtain ⟨p,u,z,r,run,ok⟩ := prepared_of wide state.toMapped clean
        (elect.extended _ _ _ _ _ _ _ _ _ _ _ state clean)
        (elect.elected _ _ _ _ _ _ _ _ _ _ _ state finished ask)
        (elect.ordered _ _ _ _ _ _ _ _ _ _ _ state finished ask) n e new
      simp only [run,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
      exact ⟨_,p,u,z,rfl,fun _ => ⟨ok.stable,ok.nodes,ok.rows,ok.links,ok.patterns,ok.arena,
        ok.places,ok.kept,ok.origins,ok.targets,ok.routes,ok.named,ok.lifted,ok.applications,
        ok.issues⟩⟩
  · exact ⟨e,h,t,n,rfl,same⟩

/-- Every rewrite of the stage returns. -/
theorem rewriting_of (wide : Usize.max ≠ 4294967295) (elect : Elections) :
    Schedule.Rewriting := fun _ _ _ _ _ _ _ _ _ _ _ state => by
  obtain ⟨r,p,u,z,run,_⟩ := apply_of wide elect state
  exact ⟨_,run⟩

/-- What the rewrite of an admitted program leaves behind. -/
theorem rewritten_of (wide : Usize.max ≠ 4294967295) (elect : Elections)
    {r p u z} (state : Schedule.Rewrote l a s f k m g t h c n r p u z) (clean : m.failure = none) :
    Applied h t r p u := by
  obtain ⟨r',p',u',z',run,ok⟩ := apply_of wide elect state.toChosen
  cases Result.ok_injective (run.symm.trans state.rewrote)
  exact ok clean

end RustM4.Configured.SourceScheduledRewriting
