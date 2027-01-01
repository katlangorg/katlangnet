import Proofs.M4.SourceRecordingBase
import Proofs.M4.SourceSettlingWidths

/-! The size of a resolved program. The passes add fewer than 2^60 expressions
and the selection at most 2^59 lists of patterns. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceAdmission.SourceBranches
open SourceScheduledSettlement (finishes via iter_runs opened)
open SourceScheduledResolution (NarrowRoom FallbackRoom narrow_room fallback_room)
open SourceScheduledRewriting (Falls Extended Elected Elections Under Inside Readable State
  wide_max ready blank_map input_falls distinct_sum picked nodesEach rowsEach entriesEach
  prepared_runs blank_noted written_holders)
open Host.Storage (cells)

variable {l : Loaded} {a b : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n z : budget.Meter} {g h p : graph.Graph} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites} {e o : reports.Reports}

set_option maxHeartbeats 1000000 in
private theorem prepared_width (wide : Usize.max ≠ 4294967295)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) (more : Extended g h)
    (choice : Elected h c) (listed : ∀ i ∈ c.system.order.val, i ∈ s.order.val) (n : budget.Meter)
    (e : rewrite.Rewrites) (new : rewrite.Rewrites.empty = .ok e) :
    ∃ p u z r, rewrite.prepared h t s f c n e = .ok (p,u,z,r) ∧
      p.nodes.val.length ≤ 864691133018537984 := by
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
  generalize count : (c.system.order.val.map (SourceScheduledRewriting.entered s)).sum +
      c.system.order.val.length = N' at N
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
  obtain ⟨⟨p,u,z,r⟩,done,note,last,move⟩ := finishes (via (P := fun it => Rest it _) (iter_runs
      c.system.order)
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
  have size := last.left.nodes
  exact ⟨p,u,z,r,by unfold rewrite.prepared; exact done,by omega⟩

/-- The expressions and the lists of a resolved program. -/
theorem Reached.width (wide : Usize.max ≠ 4294967295) (elect : Elections)
    (R : Reached l a b k m g t h c n e o) :
    b.program.nodes.val.length ≤ 864691133018537984 ∧
      b.program.patterns.val.length ≤ 576460752336977920 := by
  have state := R.stages
  have clean := R.fine
  have more := R.more
  have nodes : h.nodes = g.nodes := by rw [more.program]
  have first := R.found.count
  constructor
  · have run := state.rewrote
    unfold rewrite.apply at run
    obtain ⟨e,new,last⟩ := returned run
    have same (eq : b.program = h) : b.program.nodes.val.length ≤ 864691133018537984 := by
      rw [eq,nodes]
      omega
    split at last
    · rename_i finished
      obtain ⟨d,ask,last⟩ := returned last
      cases d with
      | true =>
        obtain ⟨_,one⟩ := Prod.mk.inj (Result.ok_injective last)
        exact same (Prod.mk.inj one).1.symm
      | false =>
        obtain ⟨p',u',z',r',go,ok⟩ := prepared_width wide state.toMapped clean more
          (elect.elected _ _ _ _ _ _ _ _ _ _ _ state.toChosen finished ask)
          (elect.ordered _ _ _ _ _ _ _ _ _ _ _ state.toChosen finished ask) n e new
        simp only [go,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at last
        obtain ⟨_,one⟩ := Prod.mk.inj (Result.ok_injective last)
        rw [← (Prod.mk.inj one).1]
        exact ok
    · obtain ⟨_,one⟩ := Prod.mk.inj (Result.ok_injective last)
      exact same (Prod.mk.inj one).1.symm
  · have base := ready (narrow_room wide) (fallback_room wide) state.toSettled clean
    obtain ⟨settled,x,extend,detect,_⟩ := state.toMapped
    obtain ⟨input,⟨old,start⟩,_⟩ := settled
    obtain ⟨⟨u0,g0⟩,run,_,_,lists⟩ := finishes (base.detects (N := Usize.max + 1)
      (blank_map input start) extend fun _ _ n o _ => Nat.lt_succ_of_le (by scalar_tac))
    cases Result.ok_injective (run.symm.trans (detect clean))
    have room := lists.room
    have few := more.few
    have units := base.counts.1
    unfold HostRules.nodeUnits at units
    rw [R.done.patterns]
    omega

end RustM4.Configured.SourceRecording
