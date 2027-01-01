import Proofs.M4.SourceSelectingClauses
import Proofs.M4.SourceSelectingTree
import Proofs.M4.SourceSettlingBodies
import Proofs.M4.SourceSettlingWidths
import Proofs.M4.SourceScheduledSettlementSizes
import Proofs.M4.ScopeTally
import Proofs.M4.SourceReplayingOperation

/-! What a clean settlement and the detection give the first operation of a selection. The solver
pays for each body that it enters, and this bounds the bodies of the operation. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceSelecting
open SourceSealing SourceSettling
open SourceScheduledRewriting (Titled detected_of ready blank_map)
open SourceScheduledResolution (NarrowRoom FallbackRoom)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts} {k : «structure».solve.Layers}
  {m : budget.Meter} {g : graph.Graph} {t : overlay.Map}

private theorem same_order {s o : scope.Scopes} (u : Settlement.Updates s o) : s.order = o.order ∧ s.regions = o.regions := by
  induction u with
  | refl => exact ⟨rfl,rfl⟩
  | promoted _ _ ih | excluded _ _ ih => exact ih
  | flag _ _ ih => exact ih

/-- A clean settlement started with a clean meter and paid for each body of the operation. -/
theorem settled_paid (state : Schedule.Settled l a s f k m) (clean : m.failure = none) :
    a.meter.failure = none ∧ s.order.val.length ≤ 2097152 ∧ s.regions.val.length ≤ s.order.val.length := by
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  obtain ⟨order,regions⟩ := same_order (Settlement.updates call)
  have waiting : a.scopes.regions.val.length ≤ a.scopes.order.val.length := by
    obtain ⟨_,_,again,first,_⟩ := Schedule.initial_lookup
      RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions input
    cases Result.ok_injective (again.symm.trans start)
    obtain ⟨_,_,u,t,_,begun,_,_,_,history,_,_,_,_,_,same,more,_⟩ := first.owners
    have census : Census l.program t := by
      generalize l.root = root at history
      cases root with
      | none =>
        change t = u at history
        rw [history]
        exact begun.census
      | some i =>
        obtain ⟨_,_,trace⟩ := history
        exact trace.census begun.census
    rw [same,more]
    exact census.deferred
  unfold «structure».settle at call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨⟨s1,f1,k1,b⟩,run,call⟩ := returned call
  have paid : b.failure = none := by
    simp only [uncurry_apply_pair] at call
    split at call
    · rename_i yes
      exact (clean_iff _).mp yes
    · cases Result.ok_injective call
      exact clean
  unfold «structure».solve.run at run
  obtain ⟨nodes,_,run⟩ := returned run
  obtain ⟨⟨entered,c⟩,record,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  cases entered with
  | false =>
    obtain ⟨⟨_,_⟩,again,_,_,bad⟩ := finishes (record_runs a.meter (alloc.vec.Vec.len a.scopes.order))
    cases Result.ok_injective (again.symm.trans record)
    cases Result.ok_injective run
    exact absurd paid (bad rfl)
  | true =>
    simp only [ite_true] at run
    obtain ⟨x,wide,run⟩ := returned run
    obtain ⟨y,deep,run⟩ := returned run
    obtain ⟨_,sum,run⟩ := returned run
    cases Result.ok_injective sum
    obtain ⟨⟨granted',u⟩,store,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    cases granted' with
    | false =>
      obtain ⟨⟨_,_⟩,again,_,_,bad⟩ := finishes (allocate_runs c (core.num.Usize.saturating_add x y))
      cases Result.ok_injective (again.symm.trans store)
      cases Result.ok_injective run
      exact absurd paid (bad rfl)
    | true =>
      obtain ⟨first,_,most,_⟩ := recorded record
      have limit := (opened_meter start first).1
      have few := (granted (by rw [most]; exact limit) wide deep store).1
      refine ⟨first,?_,by rw [order,regions]; exact waiting⟩
      rw [order]
      simpa using few

/-- Facts about the first operation that other parts of the proof supply. -/
structure Supplied : Prop where
  names : ∀ l a s f k m g t, Schedule.Mapped l a s f k m g t → m.failure = none → Naming g
  patterns : ∀ l a s f k m g t, Schedule.Mapped l a s f k m g t → m.failure = none →
    ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p
  words : ∀ l a s f k m g t, Schedule.Mapped l a s f k m g t → m.failure = none →
    g.names.words.val.length < Usize.max
  limits : ∀ l a s f k m, Schedule.Settled l a s f k m →
    m.max_storage = a.meter.max_storage ∧ m.max_work = a.meter.max_work
  work : ∀ l a old, Schedule.Input l → katlang_kernel.begin l = .ok (a,old,l.root) →
    7 * a.meter.max_work.val < Usize.max

/-- All words that the stored lists hold themselves, one entry for each place. -/
private theorem spelled_words {vs : List (alloc.vec.Vec graph.Pattern)} {N : Nat}
    (sum : (vs.map fun v => v.val.length).sum ≤ N) :
    ∃ ns : List Nat, ns.length ≤ N ∧ (∀ x ∈ ns, ∃ v ∈ vs, ∃ p ∈ v.val, ∃ n, spelled p = some n ∧ n.val = x) ∧
      ∀ v ∈ vs, ∀ p ∈ v.val, ∀ n, spelled p = some n → n.val ∈ ns := by
  refine ⟨vs.flatMap fun v => v.val.filterMap fun p => (spelled p).map (·.val),?_,?_,?_⟩
  · refine Nat.le_trans ?_ sum
    clear sum
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (List.length_filterMap_le _ _) ih
  · intro x mem
    obtain ⟨v,hit,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨p,inside,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨n,read,same⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨v,hit,p,inside,n,read,same⟩
  · intro v hit p inside n read
    exact List.mem_flatMap.mpr ⟨v,hit,List.mem_filterMap.mpr ⟨p,inside,by rw [read]; rfl⟩⟩

/-- The detected program satisfies what the first operation of a selection asks for. -/
theorem awaited (narrow : NarrowRoom) (few : FallbackRoom) (supplied : Supplied)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    ∃ W D, Awaited g s f t (Placed s) W D 1342177280 m := by
  have settled := state.toSettled
  have found := detected_of narrow few state clean
  have under := detected_under narrow few state clean
  obtain ⟨W,planted⟩ := source_selection_rows narrow few state clean
  obtain ⟨D,furnished⟩ := source_selection_bodies narrow few state clean
  obtain ⟨first,entered,regions⟩ := settled_paid settled clean
  obtain ⟨walks,sum⟩ := source_detected_lists narrow few state clean
  obtain ⟨storage,work⟩ := supplied.limits _ _ _ _ _ _ settled
  have words := supplied.words _ _ _ _ _ _ _ _ state clean
  have lists := supplied.patterns _ _ _ _ _ _ _ _ state clean
  have base := ready narrow few settled clean
  have units := base.counts.1
  unfold HostRules.nodeUnits at units
  obtain ⟨input,⟨old,start⟩,_⟩ := settled
  have size : g.patterns.val.length ≤ 33554432 := by
    obtain ⟨_,x,extend,detect,_⟩ := state
    obtain ⟨⟨_,_⟩,run,_,_,lists⟩ := finishes (base.detects (N := Usize.max + 1) (blank_map input start) extend
      fun _ _ n o _ => Nat.lt_succ_of_le (by scalar_tac))
    cases Result.ok_injective (run.symm.trans (detect clean))
    have := lists.room
    omega
  have large : 4294967295 ≤ Usize.max := RustM3.spaceForSource
  have shelf : Shelf g 134217728 150994944 := by
    refine ⟨walks,?_⟩
    obtain ⟨ns,count,sources,stored⟩ := spelled_words sum
    have low : ∀ v ∈ g.patterns.val, ∀ p ∈ v.val, ∀ n, spelled p = some n →
        n.val < g.names.words.val.length := by
      intro v hit p inside n read
      have good := (lists v hit p inside).1
      unfold spelled at read
      cases kind : p.kind <;> rw [kind] at read good <;> dsimp only at read good
      · cases read; exact good
      all_goals first
        | (cases read; exact good)
        | cases read
    refine ⟨ns,count,?_,fun v hit p inside => ⟨fun n read => ⟨stored v hit p inside n read,?_⟩,(lists v hit p inside).2⟩⟩
    · intro x mem
      obtain ⟨v,hit,p,inside,n,read,rfl⟩ := sources x mem
      exact low v hit p inside n read
    · have := low v hit p inside n read
      omega
  have filled : 0 < g.patterns.val.length := by
    obtain ⟨_,_,again,look,_⟩ := Schedule.initial_lookup
      RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions input
    cases Result.ok_injective (again.symm.trans start)
    obtain ⟨_,_,_,_,outer,_⟩ := look.owners
    obtain ⟨v,read,_⟩ := outer.heads
    have low := (List.getElem?_eq_some_iff.mp read).choose
    have same : a.program = l.program := (begin_fields start).1
    have grow := under.patterns.length_le
    rw [same] at grow
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) low) grow
  exact ⟨W,D,{
    world := source_selection_world narrow few state clean
    titled := ⟨found.named.1,fun n mem => under.written (found.named.2 n mem)⟩
    planted
    furnished
    steps := by omega
    bodies := (detected_inside narrow few state clean).bodies
    tree := source_scope_tree narrow few state.toSettled clean
    arms := counted_first state.toSettled found
    names := supplied.names _ _ _ _ _ _ _ _ state clean
    shelf
    filled
    few := size
    size := by have := under.count; omega
    entered
    regions := by omega
    limit := by rw [storage]; exact (opened_meter start first).1
    work := by rw [work]; exact supplied.work _ _ _ input start }⟩

end RustM4.Configured.SourceReplaying
