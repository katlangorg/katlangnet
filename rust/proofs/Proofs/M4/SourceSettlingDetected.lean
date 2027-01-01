import Proofs.M4.SourceSettlingTrees

/-! The detected program holds a finished copy of every written row, and the
copies of all levels together stay below `2 ^ 27` places. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel Ownership
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Grown DetectedTrees ready blank_map distinct_sum)

/-- What a clean settlement offers to the walks after it. -/
theorem settled_ready {l : Loaded} {a : Analysis} {s f k m} (narrow : NarrowRoom)
    (few : FallbackRoom) (state : Schedule.Settled l a s f k m) (clean : m.failure = none) :
    Ready a.program s := by
  obtain ⟨_,_,_,_,_,_,built,_⟩ := settled_built state
  exact ⟨fun n ⟨l,mem,hit⟩ => (ready narrow few state clean).known.uses l mem n hit,built.parts⟩

/-- The written rows of all levels with their prices. -/
private theorem settled_prices {l : Loaded} {a : Analysis} {s f k m} (narrow : NarrowRoom)
    (few : FallbackRoom) (state : Schedule.Settled l a s f k m) (clean : m.failure = none) :
    ∃ w : graph.Node → Nat,
      (∀ l ∈ s.levels.val, ∀ r ∈ l.written.val, Paid a.program (w r.value) r.value) ∧
      (s.levels.val.map fun l => (l.written.val.map fun r => w r.value).sum).sum ≤ 134217728 := by
  have base := ready narrow few state clean
  obtain ⟨bodies,nodes,side,up,write,part,built,_⟩ := settled_built state
  obtain ⟨form,_,listed,once⟩ := settled_forest state base.known.ground.members
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  obtain ⟨_,start⟩ := state.start
  obtain ⟨same,_,_⟩ := begin_fields start
  have ledger := SourceReachedSettlement.Marks.input_ledger actions state.input
  rw [← same] at ledger
  obtain ⟨w,paid,total⟩ := priced_rows part ledger.1 listed once built form
  refine ⟨w,paid,?_⟩
  have units := base.counts.1
  unfold HostRules.nodeUnits at units
  have sums : ∀ ls : List scope.Level,
      (ls.map fun l => (l.written.val.map fun r => w r.value).sum).sum =
        ((ls.flatMap fun l => l.written.val.map (·.value)).map w).sum := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih,
        List.map_map]
      rfl
  rw [sums]
  omega

/-- Distinct levels together cost at most the sum over the whole table. -/
theorem distinct_levels (s : scope.Scopes) (cost : scope.Level → Nat) {T : Nat}
    (total : (s.levels.val.map cost).sum ≤ T) {xs : List graph.Instance} (once : xs.Nodup) :
    (xs.map fun i => match s.levels.val[i.val]? with | some l => cost l | none => 0).sum ≤ T := by
  let own : graph.Instance → Nat := fun i => match s.levels.val[i.val]? with
    | some l => cost l
    | none => 0
  have cut : (xs.map own).sum =
      ((xs.filter fun i => decide (i.val < s.levels.val.length)).map own).sum := by
    clear once
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases low : x.val < s.levels.val.length
      · simp only [List.map_cons,List.sum_cons,ih,low,decide_true,List.filter_cons_of_pos]
      have zero : own x = 0 := by
        simp only [own,List.getElem?_eq_none (Nat.le_of_not_lt low)]
      simp only [List.map_cons,List.sum_cons,zero,Nat.zero_add,ih]
      rw [List.filter_cons_of_neg (by simpa using low)]
  change (xs.map own).sum ≤ T
  rw [cut]
  refine (distinct_sum s.levels.val cost (once.filter _)
    (fun i hit => of_decide_eq_true (List.mem_filter.mp hit).2) own fun i _ l read => ?_).trans
        total
  simp only [own,read]
  exact le_rfl

/-- The detected expression below every written row is stored and finite, within one bound for
all levels. -/
theorem source_detected_trees (narrow : NarrowRoom) (few : FallbackRoom) : DetectedTrees := by
  intro l a s f k m g t state clean
  have settled := state.toSettled
  obtain ⟨w,paid,total⟩ := settled_prices narrow few settled clean
  obtain ⟨_,_,_,_,_,_,built,_⟩ := settled_built settled
  obtain ⟨_,x,extend,detect,_⟩ := state
  obtain ⟨old,start⟩ := settled.start
  obtain ⟨fit,_⟩ := detection_fits (settled_ready narrow few settled clean)
    (blank_map settled.input start) extend (detect clean)
  refine ⟨fun i => match s.levels.val[i.val]? with
    | some l => (l.written.val.map fun r => w r.value).sum
    | none => 0,fun xs once => distinct_levels s _ total once,fun i v read => ?_⟩
  refine ⟨fun r => w r.value,fun r hit => ?_,by simp only [read]; exact le_rfl⟩
  have mem := List.mem_of_getElem? read
  obtain ⟨p,place,_,tree⟩ := fit.trees _ (built.rows v mem r hit)
  exact ⟨p,place,tree _ (paid v mem r hit)⟩

end RustM4.Configured.SourceSettling
