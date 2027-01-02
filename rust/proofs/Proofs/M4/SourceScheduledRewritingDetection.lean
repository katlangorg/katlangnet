import Proofs.M4.SourceScheduledRewritingEnded
import Proofs.M4.SourceScheduledRewritingHoused
import Proofs.M4.SourceScheduledRewritingVolume
import Proofs.M4.SourceParserActions
import Proofs.M4.SourceScheduleVolume

/-! The detection of an admitted program returns, and its program and places
stay inside their tables. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceAdmission.SourceBranches SourceScheduledSettlement SourceScheduledResolution
open Host.Storage (cells TermAddress)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m : budget.Meter} {b g : graph.Graph} {t x : overlay.Map}

/-- Everything a detection reads, with the counts of the loaded program. -/
structure Ready (b : graph.Graph) (z s : scope.Scopes) (f : «structure».Facts) : Prop where
  known : Known b s f
  edges : Edges b
  named : ∀ e ∈ b.nodes.val, TermAddress b b.bodies.val.length e.term
  housed : Housed b z
  ended : Ended b z s f
  counts : HostRules.nodeUnits b ≤ 33554432 ∧ HostRules.linkUnits b ≤ 134217728
  spread : Distributed b
  stock : 4 * cells b ≤ 12751600004 + Usize.max ∧ 4 * b.links.val.length ≤ 3 * Usize.max

private theorem part_of {α} {xs : List α} {f : α → Nat} {x : α} (hit : x ∈ xs) :
    f x ≤ (xs.map f).sum := List.le_sum_of_mem (List.mem_map_of_mem hit)

/-- A clean settlement gives everything that the detection reads. -/
theorem ready (narrow : NarrowRoom) (few : FallbackRoom) (state : Schedule.Settled l a s f k m)
    (clean : m.failure = none) : Ready a.program a.scopes s f := by
  have done := ended narrow few state clean
  have actions := Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  have reads := SourceReachedSettlement.input_reads input
  have ground := (entry_ground actions input start reads).1
  obtain ⟨deep,_⟩ := opening_deep actions input start
  obtain ⟨spread,_,nodes,links⟩ := Schedule.initial_counts actions input
  have stock := input_stock actions input
  obtain ⟨_,_,again,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (again.symm.trans start)
  have house := housed first.owners
  obtain ⟨same,empty,_⟩ := opened start
  have edges : Edges l.program := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := input
    exact edges
  rw [← same] at reads nodes links spread stock house edges
  obtain ⟨v,grow,kept⟩ := Lookup.Census.tracked empty call
  refine ⟨⟨done.ground,done.held,?_,?_,fun x hit => (done.traced x hit).naming,
    ⟨kept.toKeys.recovered,?_⟩,?_⟩,edges,fun e hit => ?_,house,
    done,⟨nodes,links⟩,spread,stock⟩
  · intro l hit n mem
    obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp hit
    obtain ⟨o,read,eq,_⟩ := done.lists i _ (List.getElem?_eq_getElem low)
    exact deep.uses o (List.mem_of_getElem? read) n (eq ▸ mem)
  · intro n r at_
    rw [done.sites] at at_
    exact ground.levels ▸ house.owners n.val r at_
  · intro m hit
    rw [kept.prior.recovered] at hit
    exact (unnamed empty grow).2 m hit
  · intro r hit
    have := part_of (f := fun v : alloc.vec.Vec graph.Node => v.val.length) hit
    unfold HostRules.linkUnits at links
    have := RustM3.Driver.platform
    omega
  · rcases edges.termsAt e hit with place | ⟨w,read⟩
    · exact place
    · rw [read]
      exact .ordinary (reads e hit w read)

/-- The analysis starts with no place. -/
theorem blank_map (input : Schedule.Input l) {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) : overlay.Map.empty = .ok a.map := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_parser_actions.documents
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,read,root,load,image,_,entered⟩ := input
  obtain ⟨_,_,_,_,first,run,_⟩ := SourceScheduledEntry.opened single.single live fit legal read
    (by simp [root]) load image entered
  cases Result.ok_injective (start.symm.trans run)
  exact first.map

/-- The recorded holders of a listed body are its own ones. -/
theorem Ready.written {z : scope.Scopes} (q : Ready b z s f) : ∀ i ∈ s.order.val, ∀ l,
    s.levels.val[i.val]? = some l → Ownership.Written b i l.written.val := by
  intro i hit l read
  obtain ⟨o,first,_,same,_⟩ := q.ended.lists i.val l read
  rw [same]
  exact q.housed.rows i (q.ended.order ▸ hit) o first

/-- Listed bodies enter at most as many holders as the program has members. -/
theorem Ready.turns {z : scope.Scopes} (q : Ready b z s f) {ids : List graph.Instance}
    (once : ids.Nodup) (sub : ∀ i ∈ ids, i ∈ s.order.val) :
    (ids.map (entered s)).sum + ids.length ≤ 33554432 := by
  have low : ∀ i ∈ ids, i.val < b.bodies.val.length := fun i hit =>
    q.known.ground.listed i (sub i hit)
  have one := distinct_sum b.bodies.val propertyCount once low (entered s) (by
    intro i hit a read
    have got := List.getElem?_eq_getElem (show i.val < s.levels.val.length by
      rw [q.known.ground.levels]; exact low i hit)
    unfold entered
    rw [got]
    exact written_turns read (q.written i (sub i hit) _ got) i)
  have two := distinct_sum b.bodies.val (fun _ => 1) once low (fun _ => 1) (fun _ _ _ _ => le_rfl)
  have three : (b.bodies.val.map propertyCount).sum = b.members.val.length := q.spread
  simp only [List.map_const',List.sum_replicate,smul_eq_mul,mul_one] at two
  have four := q.counts.1
  unfold HostRules.nodeUnits at four
  refine (Nat.add_le_add_right (one.trans three.le) _).trans ?_
  omega

/-- The counts that a detection of the loaded program needs. -/
theorem Ready.bodies {z : scope.Scopes} {N : Nat} (h : Ready b z s f)
    (words : ∀ id ∈ s.order.val, ∀ n o, scope.Scopes.binding s id n = .ok (some o) →
      o.capture.name.val < N) :
    ∃ e t, Bodies N b s f s.order.val e t ∧ e ≤ 4194304 ∧
      t + s.order.val.length ≤ 33554432 ∧ s.order.val.length ≤ b.bodies.val.length := by
  have large := RustM3.Driver.platform
  have order := h.ended.order
  have low : ∀ i ∈ s.order.val, i.val < b.bodies.val.length := h.known.ground.listed
  have once : s.order.val.Nodup := order ▸ h.housed.once
  have spans : ∀ i, span s i = span z i := by
    intro i
    unfold span
    cases read : s.levels.val[i.val]? with
    | none =>
      have high := List.getElem?_eq_none_iff.mp read
      rw [h.ended.count] at high
      rw [List.getElem?_eq_none high]
    | some l =>
      obtain ⟨o,first,same,_⟩ := h.ended.lists i.val l read
      rw [first]
      exact congrArg (fun v : alloc.vec.Vec graph.Node => v.val.length) same
  have level : ∀ i ∈ s.order.val, ∃ l, s.levels.val[i.val]? = some l := fun i hit =>
    ⟨_,List.getElem?_eq_getElem (by rw [h.known.ground.levels]; exact low i hit)⟩
  refine ⟨_,_,⟨?_,rfl,rfl⟩,?_,?_,?_⟩
  · intro id hit
    obtain ⟨l,read⟩ := level id hit
    refine ⟨l,_,_,low id hit,read,rfl,rfl,written_holders (h.written id hit l read) h.edges.members,
      ?_,words id hit⟩
    intro x got
    have wide := h.ended.wide id x got
    have small := h.ended.small id (order ▸ hit)
    omega
  · have all := h.ended.all
    unfold SourceReachedSettlement.total at all
    rw [order,List.map_congr_left fun i _ => spans i]
    exact all
  · exact h.turns once fun _ hit => hit
  · have two := distinct_sum b.bodies.val (fun _ => 1) once low (fun _ => 1)
      (fun _ _ _ _ => le_rfl)
    simpa using two

/-- What the loaded program stores is inside its tables. -/
theorem Ready.inside {z : scope.Scopes} (h : Ready b z s f) : Inside b := by
  refine ⟨h.edges.entries,h.named,h.edges.rows,h.edges.chains,?_⟩
  intro v hit
  have := part_of (f := fun v : alloc.vec.Vec graph.Link => v.val.length) hit
  have links := h.counts.2
  unfold HostRules.linkUnits at links
  have large := RustM3.Driver.platform
  omega

/-- A detection from fresh places returns inside exact counts. -/
theorem Ready.detects {z : scope.Scopes} {N : Nat} (h : Ready b z s f) {old : overlay.Map}
    (blank : overlay.Map.empty = .ok old) (extend : overlay.Map.extend old b = .ok x)
    (words : ∀ id ∈ s.order.val, ∀ n o, scope.Scopes.binding s id n = .ok (some o) →
      o.capture.name.val < N) :
    overlay.Map.detect x b f s ⦃ u g =>
      State (Source b s) b 268435456 (b.rows.val.length + 205520896) u g 0 0 536870912 ∧ Named b 0 u ∧
        Lists N b g (b.patterns.val.length + b.bodies.val.length) 0 ⦄ := by
  have large := RustM3.Driver.platform
  obtain ⟨e,t,bodies,few,turns,ordered⟩ := h.bodies words
  obtain ⟨_,again,place⟩ := _root_.RustM4.Configured.fresh_map b blank
  cases Result.ok_injective (extend.symm.trans again)
  have none : old.places.val = [] ∧ Aligned old.named ∧ old.named.entries.val = [] := by
    obtain ⟨v,make,ok,size,_⟩ := Ownership.empty graph.Node
    unfold overlay.Map.empty at blank
    simp only [make,bind_ok] at blank
    cases Result.ok_injective blank
    exact ⟨rfl,ok,by simpa using size⟩
  have slots := h.edges.room.slots
  have cell : cells b = b.bodies.val.length + b.levels.val.length + b.nodes.val.length +
      2*b.rows.val.length + 2*b.patterns.val.length := rfl
  have stock := h.stock.2
  have units := h.counts.1
  unfold HostRules.nodeUnits at units
  have links := h.counts.2
  unfold HostRules.linkUnits at links
  have wrote : ∀ (i : Nat) p, x.places.val[i]? = some p →
      ∃ n : graph.Node, n.val = i ∧ i < b.nodes.val.length ∧ p = Lifting.writtenPlace n := by
    intro i p read
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [place.size] at low
    have cap := low.trans_le b.nodes.property
    obtain ⟨n,rfl⟩ : ∃ n : Usize, n.val = i := ⟨Usize.ofNatCore i (by
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega),rfl⟩
    exact ⟨n,rfl,low,Option.some.inj (read.symm.trans
      (place.fresh n (by simp [none.1]) low))⟩
  have start : State (Source b s) b 268435456 (b.rows.val.length + 205520896) x b (0 + 2*e)
      (0 + e + 2*(t + s.order.val.length)) (536870912 + e) := by
    refine ⟨.refl b,h.inside,
      ⟨place.size,?_,?_,?_⟩,⟨by omega,by omega,by omega,⟨by omega,by omega⟩,?_⟩,?_⟩
    · intro i p read n eq
      obtain ⟨w,rfl,low,rfl⟩ := wrote i p read
      cases eq
      exact .inl ⟨rfl,low⟩
    · intro p hit
      obtain ⟨i,_,read⟩ := List.mem_iff_getElem.mp hit
      obtain ⟨w,rfl,low,rfl⟩ := wrote i p (List.getElem?_eq_some_iff.mpr ⟨_,read⟩)
      exact ⟨low,low⟩
    · intro p hit q eq
      obtain ⟨i,_,read⟩ := List.mem_iff_getElem.mp hit
      obtain ⟨w,rfl,low,rfl⟩ := wrote i p (List.getElem?_eq_some_iff.mpr ⟨_,read⟩)
      cases eq
    · intro v hit
      have := part_of (f := fun v : alloc.vec.Vec graph.Node => v.val.length) hit
      omega
    · intro j e high read
      rw [List.getElem?_eq_none high] at read
      cases read
  have names : Named b (0 + e) x := by
    refine ⟨by rw [place.index]; exact none.2.1,?_,?_⟩
    · rw [place.index,none.2.2]; simp
    · rw [place.index,none.2.2]; simp; omega
  have lists : Lists N b b (b.patterns.val.length + b.bodies.val.length)
      (0 + s.order.val.length) := by
    refine ⟨by omega,by omega,fun i v high read => ?_⟩
    rw [List.getElem?_eq_none high] at read
    cases read
  exact detect_runs h.known bodies start names lists

/-- Every detection of the stage returns. -/
theorem detection_of (narrow : NarrowRoom) (few : FallbackRoom) : Schedule.Detection := by
  intro l a s f k m state clean x extend
  have base := ready narrow few state clean
  obtain ⟨input,⟨old,start⟩,_⟩ := state
  obtain ⟨⟨u,g⟩,run,_⟩ := finishes (base.detects (N := Usize.max + 1)
    (blank_map input start) extend fun _ _ n o _ => Nat.lt_succ_of_le (by scalar_tac))
  exact ⟨_,run⟩

/-- What the detection of an admitted program leaves behind. -/
theorem detected_of (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) : Detected a s g t := by
  have base := ready narrow few state.toSettled clean
  obtain ⟨settled,x,extend,detect,_⟩ := state
  obtain ⟨input,⟨old,start⟩,_⟩ := settled
  have call := detect clean
  have blank := blank_map input start
  obtain ⟨⟨u,h⟩,run,moved,named,lists⟩ := finishes (base.detects (N := Usize.max + 1) blank extend
    fun _ _ n o _ => Nat.lt_succ_of_le (by scalar_tac))
  cases Result.ok_injective (run.symm.trans call)
  have under := moved.under
  have stock := base.stock.1
  have nodes := moved.left.nodes
  have rows := moved.left.rows
  have room := lists.room
  have units := base.counts.1
  unfold HostRules.nodeUnits at units
  refine ⟨under.stable,under.nodes,under.rows,under.links,under.patterns,?_,?_,?_,?_,
    moved.placed.length,moved.placed.origins,moved.placed.targets,?_,named.aligned,named.written⟩
  · intro i v high read p hit
    obtain ⟨⟨c,kind,_⟩,_⟩ := (lists.fresh i v high read).2 p hit
    exact ⟨c,kind⟩
  · intro small
    have wide := wide_max small
    have one : cells a.program = a.program.bodies.val.length + a.program.levels.val.length +
      a.program.nodes.val.length + 2*a.program.rows.val.length +
        2*a.program.patterns.val.length := rfl
    have two : cells g = g.bodies.val.length + g.levels.val.length + g.nodes.val.length +
      2*g.rows.val.length + 2*g.patterns.val.length := rfl
    have three := under.count
    have four : g.levels = a.program.levels := under.stable.levels
    rw [four] at two
    omega
  · intro fine words size
    obtain ⟨⟨u',h'⟩,again,_,_,lists⟩ := finishes (base.detects blank extend words)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans again))
    have links := base.counts.2
    unfold HostRules.linkUnits at links
    have large := RustM3.Driver.platform
    have inside := moved.inside
    refine ⟨size,?_,inside.chains,inside.bodies,inside.terms,inside.rows,inside.operands,?_⟩
    · intro v hit
      obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp hit
      by_cases old : i < a.program.patterns.val.length
      · have eq := (under.patterns.getElem old)
        rw [← eq]
        have := part_of (f := fun v : alloc.vec.Vec graph.Pattern => v.val.length)
          (List.getElem_mem old)
        omega
      · exact (lists.fresh i _ (by omega) (List.getElem?_eq_getElem low)).1
    · intro v hit p mem
      have words : a.program.names.words = g.names.words := by rw [under.stable.names]
      have grow := under.patterns.length_le
      obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp hit
      by_cases old : i < a.program.patterns.val.length
      · have eq := (under.patterns.getElem old)
        rw [← eq] at mem
        obtain ⟨kind,site⟩ := fine _ (List.getElem_mem old) p mem
        refine ⟨?_,site⟩
        rw [words] at kind
        revert kind
        cases p.kind <;> simp only [imp_self] <;> intro kind <;> omega
      · obtain ⟨⟨c,kind,bound⟩,none⟩ := (lists.fresh i _ (by omega)
          (List.getElem?_eq_getElem low)).2 p mem
        refine ⟨?_,by rw [none]; trivial⟩
        rw [kind]
        exact words ▸ bound
  · omega
  · intro p hit q eq
    rw [under.stable.members]
    exact moved.placed.routes p hit q eq

end RustM4.Configured.SourceScheduledRewriting
