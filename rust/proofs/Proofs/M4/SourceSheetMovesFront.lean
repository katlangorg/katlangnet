import Proofs.M4.SourceSheetMovesReplay
import Proofs.M4.SourceSheetMovesRewriting
import Proofs.M4.Applied

/-! Separate the space taken by pattern lists from the fixed part of
the graph. Recover the input place table from successful completion. -/

namespace RustM4.Sheet.SourceSheetMoves.Tables

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.Idle (Range singleton recorded)
open signature (Selection)

variable {c d e : Selection} {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m u : budget.Meter} {o : Opening} {q : Picked o} {p : Survey q}

structure Space (g h : graph.Graph) : Prop where
  groups : h.patterns.val.length ≤ g.patterns.val.length + 8388608
  items : (h.patterns.val.map fun v => v.val.length).sum ≤
    (g.patterns.val.map fun v => v.val.length).sum + 33554432
  fresh : ∀ v ∈ h.patterns.val, v ∉ g.patterns.val → ∀ p ∈ v.val, Host.Bounds.Pattern h p

theorem Space.extra (same : Lists g h) (s : Space g h) : Extra g h := by
  obtain ⟨groups,items,fresh⟩ := s
  refine ⟨?_,?_,?_,?_,?_,fresh⟩
  · rw [same.eq]
    constructor <;> simp only [HostRules.nodeUnits,HostRules.linkUnits,Host.Storage.cells] <;> omega
  all_goals rw [same.eq]; intros x mem no; exact (no mem).elim

def PatternStorage : Prop :=
  ∀ {o : Opening} (q : Picked o), Share o q.b 1 → Answers q.toSettled →
    ∀ p : Survey q, p.result.ranges = recorded → Replayed p → Space q.h q.k

theorem replay_tables (room : PatternStorage) : ReplayTables := by
  intro o q share answers p written again
  obtain ⟨same,prior,_⟩ := replay p again share.clear
  exact ⟨same,Space.extra q.lists (room q share answers p written again),prior⟩

end RustM4.Sheet.SourceSheetMoves.Tables

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

variable {o : Opening}

theorem clear_of (q : Edited o) (done : q.ed.complete = true) :
    q.f.settled = true ∧ q.a.failure = none := by
  have finished := (Applied.all q.applyStep done).2.2.1
  have run := q.choose
  rw [signature.complete] at run
  obtain ⟨first,start,run⟩ := returned run
  have off : first.finished = false := by
    unfold signature.Selection.reopen at start
    obtain ⟨_,_,start⟩ := returned start
    obtain ⟨_,_,start⟩ := returned start
    cases Result.ok_injective start
    rfl
  have impossible : Aeneas.Std.Result.ok (q.h, first, q.a) ≠ .ok (q.k,q.sel,q.b) := by
    intro eq
    have same := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective eq)).2).1
    cases (off.symm.trans ((congrArg signature.Selection.finished same).trans finished))
  split at run
  · rename_i ready
    dsimp only at run
    split at run
    · exact (impossible run).elim
    rename_i clean
    exact ⟨ready,by simpa using clean⟩
  exact (impossible run).elim

theorem rewrite_stored (q : Edited o) (done : q.ed.complete = true) :
    Stored q.k q.k q.map := by
  have clean := (clear_of q done).2
  have state : Configured.Schedule.Mapped o.l o.s q.u q.f q.layers q.a q.h q.map :=
    ⟨⟨o.input,⟨none,o.start.run⟩,q.settle⟩,q.empty,q.extendMap,fun _ => q.detect,
      fun bad => (bad clean).elim⟩
  have found := Configured.SourceFinalSurvey.detected_of state clean
  have same : q.k.nodes = q.h.nodes := by rw [q.toPicked.lists.eq]
  refine ⟨(Growth.refl _).under,fun i low => ?_⟩
  rw [same] at low ⊢
  have lt : i.val < q.map.places.val.length := by rw [found.places]; exact low
  exact ⟨_,List.getElem?_eq_getElem lt,(found.targets _ (List.getElem_mem lt)).2⟩

end RustM4.Sheet.SourceSheetMoves
