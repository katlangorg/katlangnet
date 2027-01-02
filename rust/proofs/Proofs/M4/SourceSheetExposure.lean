import Proofs.M4.SourceSheetExposureBudget
import Proofs.M4.SourceSheetExposureCharges
import Proofs.M4.SourceSheetExposureShape
import Proofs.M4.SourceSheetExposureLevels
import Proofs.M4.SourceSheetExposureHistory
import Proofs.M4.SourceSheetExposureAllowance
import Proofs.M4.SourceSheetExposureLimits
import Proofs.M4.SourceSheetExposureReached
import Proofs.M4.SourceSheetExposureFlow
import Proofs.M4.SourceSheetExposureExpressions
import Proofs.M4.SourceSheetExposureCollect
import Proofs.M4.SourceSheetExposurePublication
import Proofs.M4.SourceSheetExposureDerive
import Proofs.M4.SourceSheetExposureReads
import Proofs.M4.SourceSheetExposureBoundary

/-! Exposure of a source worksheet. The only outstanding cost is the
margin left by resolution, before either of the two walks begins.
`observed` does not assume this margin. In particular it applies when
a walk runs out of budget.

These proofs concern the Aeneas extraction of the production kernel,
with its models of machine integers, vectors, slices and iterators. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {t : Text} {p : Parsed} {g : graph.Graph} {l : Loaded}
  {x : graph.Algorithm} {row : graph.Node} {c : Option Cast}
  {m : budget.Meter} {s r : Analysis} {u : scope.Scopes}

/-- On every return the completion bit reflects the meter, and even
a stopped read check keeps the validated report. The two charge bounds
are independent of each other and of the completion bit. -/
theorem observed {n e k} (entry : Entered t p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) (post : Solved t g l r p.worksheet)
    (cover : scope.Scopes.complete r.scopes r.program = .ok u)
    (valid : reports.validation.Reports.validate r.reports r.program u r.facts true = .ok n)
    (call : exposure.derive r.program u r.facts r.map (some 0#usize) true r.meter = .ok (e,k)) :
    Pays r.meter k (collecting p.worksheet) (lookups p.worksheet) ∧
    (e.complete = true ↔ k.failure = none) ∧ e.provisional.val = [] ∧ e.solved.val = [] ∧
    (e.complete = true → e.levels.links.val = Access.physical r.program u ∧
      e.members.val = List.replicate r.program.members.val.length (alloc.vec.Vec.new _) ∧ e.rows = none) ∧
    ∀ z, check_reads {r with scopes := u, reports := n, meter := k, exposure := e} 0#usize = .ok z →
      z.reports = n ∧ z.reports.errors.val = 0 ∧ Pays k z.meter (checking p.worksheet) 0 := by
  obtain ⟨clear,ready,clean⟩ := reached entry start run post cover
  obtain ⟨paid,done,early,empty,published⟩ := derive ready clear call
  refine ⟨paid,done,early,empty,fun yes => ?_,fun z check => ?_⟩
  · obtain ⟨levels,members,f,rows⟩ := published yes
    obtain ⟨trace,_⟩ := resolution start run post.complete post.clear
    obtain ⟨_,_,_,load⟩ := entry.acquired
    have root := trace.root.trans (start.fields.root.trans load.root)
    exact ⟨levels,members,Result.ok_injective (rows.symm.trans (row_inputs (a := r) post root))⟩
  · obtain ⟨same,price⟩ := read_check (m := k) (n := n) (e := e) ready.board check
    exact ⟨same,by rw [same]; exact clean n valid,price⟩

/-- Exact costs for the calls in the consumer. This counts refused
attempts as well. In particular a failed check can only have inherited
a failure or exhausted work. It spends no owner lookups. -/
theorem counters {n e k} (entry : Entered t p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) (post : Solved t g l r p.worksheet)
    (cover : scope.Scopes.complete r.scopes r.program = .ok u)
    (valid : reports.validation.Reports.validate r.reports r.program u r.facts true = .ok n)
    (call : exposure.derive r.program u r.facts r.map (some 0#usize) true r.meter = .ok (e,k)) :
    ∃ d b, d ≤ collecting p.worksheet ∧ b ≤ lookups p.worksheet ∧ Effect r.meter k d b ∧
      (e.complete = true ↔ r.meter.work.val + d ≤ m.max_work.val ∧
        r.meter.reads.val + b ≤ m.max_reads.val) ∧
      ∀ z, check_reads {r with scopes := u, reports := n, meter := k, exposure := e} 0#usize = .ok z →
        z.reports.errors.val = 0 ∧ ∃ j, j ≤ checking p.worksheet ∧ Effect k z.meter j 0 ∧
        (z.meter.failure = none ↔ r.meter.work.val + (d+j) ≤ m.max_work.val ∧
          r.meter.reads.val + b ≤ m.max_reads.val) := by
  obtain ⟨clear,within,time,reads,_⟩ := limits entry start run post.complete post.clear
  obtain ⟨⟨d,b,low,few,first⟩,done,_,_,_,check⟩ := observed entry start run post cover valid call
  have one := first.effect within
  refine ⟨d,b,low,few,one,?_,fun z read => ?_⟩
  · simp only [done,one.clear,clear,time,reads,true_and]
  obtain ⟨_,clean,j,q,le,zero,last⟩ := check z read
  cases Nat.eq_zero_of_le_zero zero
  have two := last.effect one.within
  exact ⟨clean,j,le,two,by simpa only [clear,time,reads,true_and,Nat.add_zero] using (one.trans two).clear⟩

/-- Only the work of the two passes and, for a parameter use, one
additional owner lookup. The comparison is with the opening limits.
There is no premise about a later field, return or admission. -/
def ResolutionReserve : Prop :=
  ∀ {t p g l x row c}, Entered t p g l x row c → ∀ {m s}, Started l m s →
    ∀ r, resolve s l.root = .ok r → Solved t g l r p.worksheet →
      r.meter.work.val + work p.worksheet ≤ m.max_work.val ∧
      (lookups p.worksheet = 1 → r.meter.reads.val < m.max_reads.val)

/-- The worksheet-specific margin suffices. A literal or a declaration
with a constant body needs no additional owner lookup. -/
theorem exposed (entry : Entered t p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) (post : Solved t g l r p.worksheet)
    (time : r.meter.work.val + work p.worksheet ≤ m.max_work.val)
    (read : lookups p.worksheet = 1 → r.meter.reads.val < m.max_reads.val) : Exposed r := by
  obtain ⟨clear,within,workCap,readCap,_⟩ := limits entry start run post.complete post.clear
  have room : Room r.meter (work p.worksheet) (lookups p.worksheet) := by
    refine ⟨clear,by rwa [workCap],?_,within.cancel⟩
    have bound := (charges entry).2.2
    have paid := within.reads
    rw [readCap] at paid ⊢
    omega
  intro u n e k cover valid call
  obtain ⟨paid,done,_,_,_,check⟩ := observed entry start run post cover valid call
  have left := paid.reserve (checking p.worksheet) 0 room
  refine ⟨done.mpr left.clear,fun z call => ?_⟩
  obtain ⟨_,clean,price⟩ := check z call
  exact ⟨price.finish left,clean⟩

theorem source_sheet_exposure_of (reserve : ResolutionReserve) : Exposing := by
  intro t p g l x row c entry m s start r run post
  obtain ⟨time,read⟩ := reserve entry start r run post
  exact exposed entry start run post time read


/-- Localize any failure to the charges of the earlier passes. Work
would have to be within the last 1/128 of the opening limit. For a
lookup failure, selection would already have consumed every lookup. -/
theorem shortfall (entry : Entered t p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) (post : Solved t g l r p.worksheet) (failed : ¬ Exposed r) :
    ∃ a b, StagesOf s r a b ∧
      (127 * m.max_work.val < 128 * r.meter.work.val ∧
       m.max_work.val < a.work.val + (b.work.val - a.work.val) +
         (r.meter.work.val - b.work.val) + work p.worksheet ∨
       lookups p.worksheet = 1 ∧ b.reads = m.max_reads) := by
  obtain ⟨_,a,b,h⟩ := meter_stages start run post.complete post.clear
  obtain ⟨_,within,_,reads,bound,_⟩ := limits entry start run post.complete post.clear
  obtain ⟨_,_,room⟩ := allowance entry start
  have zero := room.less (Nat.zero_le _) (Nat.zero_le _)
  have initial : Within s.meter := by
    rw [start.fields.clock]
    exact ⟨zero.cancel,zero.time,zero.reads⟩
  obtain ⟨ready,x,_⟩ := h.second.cost (h.first.within initial)
  have y := (h.last.path.cost ready).2.1
  refine ⟨a,b,h,?_⟩
  by_cases time : r.meter.work.val + work p.worksheet ≤ m.max_work.val
  · have full : ¬ (lookups p.worksheet = 1 → r.meter.reads.val < m.max_reads.val) :=
      fun enough => failed (exposed entry start run post time enough)
    push Not at full
    rw [← h.last.reads,← reads]
    exact .inr ⟨full.1,UScalar.eq_of_val_eq (Nat.le_antisymm within.reads (reads.symm ▸ full.2))⟩
  exact .inl ⟨by omega,by omega⟩

end RustM4.Sheet.SourceSheetExposure
