import Proofs.M4.SourceSheetMovesUnit
import Proofs.M4.SourceFinalSurveyReturned
import Proofs.M4.SourceChainCharges

/-! Recover the actual units and initial diagnostics. This is the
first half of SourceFinalSurvey.selected_tables, keeping the Begun
witness before it gets consumed by source_selected. -/

namespace RustM4.Sheet.SourceSheetMoves.Tables

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.Idle (Range singleton recorded)
open signature (Selection)

variable {c d e : Selection} {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m u : budget.Meter} {o : Opening} {q : Picked o} {p : Survey q}

open Aeneas Result Configured
open SourceFinalSurvey SourceChoosing SourceSelecting SourceSealing SourceScheduledSettlement
open SourceReplaying (settled_paid source_settled_limits empty_fields)
open SourceScheduledRewriting (blank_map)
open SourceSettling (Placed)
open SourceAdmission.SourceMeter (spending allocation)

private theorem tables {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m u : budget.Meter} {g h : graph.Graph} {t : overlay.Map}
    {c c1 d : signature.Selection} {y : signature.System}
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none)
    (start : signature.Selection.empty = .ok c)
    (one : signature.Selection.reopen c g = .ok c1)
    (two : signature.equations.System.analyze c1.system g s f m = .ok (y,h,u))
    (three : signature.Selection.prepare {c1 with system := y} = .ok d) (paid : u.failure = none)
    : ∃ W D T own, Begun h s f t (Placed s) W D T 402653184 150994944 52428800 0 0 own d u := by
  have settled := state.toSettled
  have found := detected_of state clean
  obtain ⟨W,planted⟩ := (survey_step% selected_tables source_selection_rows) state clean
  obtain ⟨D,furnished⟩ := (survey_step% selected_tables source_selection_bodies) state clean
  obtain ⟨first,entered,regions⟩ := settled_paid settled clean
  obtain ⟨walks,sum⟩ := (survey_step% selected_tables source_detected_lists) state clean
  obtain ⟨storage,_⟩ := source_settled_limits _ _ _ _ _ _ settled
  have words := (survey_step% selected_tables source_detected_words) state clean
  have lists := ((survey_step% selected_tables source_detected_handles) state clean).patterns
  have base := ready settled clean
  have units := base.counts.1
  unfold HostRules.nodeUnits at units
  obtain ⟨input,⟨old,entry⟩,_⟩ := settled
  have size : g.patterns.val.length ≤ 33554432 := by
    obtain ⟨_,x,extend,detect,_⟩ := state
    obtain ⟨⟨_,_⟩,run,_,_,lists⟩ := finishes (base.detects (N := Usize.max + 1) (blank_map input entry) extend
      fun _ _ n o _ => Nat.lt_succ_of_le (by scalar_tac))
    cases Result.ok_injective (run.symm.trans (detect clean))
    have := lists.room
    omega
  have large : 4294967295 ≤ Usize.max := RustM3.spaceForSource
  have shelf : Shelf g 134217728 150994944 := by
    refine ⟨walks,?_⟩
    obtain ⟨ns,count,sources,stored⟩ := (survey_step% SourceReplaying.awaited spelled_words) sum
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
  have limit : m.max_storage.val ≤ 16777216 := by rw [storage]; exact (opened_meter entry first).1
  obtain ⟨_,_,_,_,equations,_⟩ := empty_fields start
  have rest : Rested g t (Placed s) W c 0 0 := source_selection_rested start
  have run : starting c g s f m = .ok (d,h,u) := by
    unfold starting
    rw [one,bind_ok,two,bind_ok]
    simp only [uncurry_apply_pair]
    rw [three,bind_ok]
  have total := planted.total
  have conflicts : c.system.conflicts.val = [] := by
    simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
      bind_ok] at start
    cases Result.ok_injective start
    simp
  obtain ⟨⟨d',h',u'⟩,run',_,_,good,_⟩ := finishes (source_selection_begins (M := 402653184) (P := 52428800)
    ((survey_step% selected_tables source_selection_world) state clean) planted furnished (by omega)
    (detected_inside state clean).bodies ((survey_step% selected_tables source_scope_tree) state.toSettled clean) rest (by omega)
    (fun own alone _ => by have := total own alone; omega) (by rw [conflicts]; simp) (by rw [equations]; simp; omega)
    (by omega) shelf (by omega) (by omega) (by omega) clean (by omega)
    (counted_first state.toSettled found))
  cases Result.ok_injective (run'.symm.trans run)
  obtain ⟨own,begun⟩ := good paid
  exact ⟨W,D,_,own,begun⟩

private theorem clear {y z} (call : signature.equations.System.analyze y g s f m = .ok (z,h,u))
    (ok : u.failure = none) : m.failure = none := by
  rw [signature.equations.System.analyze] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨b,t⟩,pay,call⟩ := returned call
  apply (spending pay).clean
  cases b
  · cases Result.ok_injective call; exact ok
  obtain ⟨⟨a,_⟩,cost,call⟩ := returned call
  apply (allocation cost).clean
  cases a
  · cases Result.ok_injective call; exact ok
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ok

theorem mapped (p : Survey q) :
    Schedule.Mapped o.l o.s q.u q.f q.layers q.a q.h q.map ∧ q.a.failure = none := by
  obtain ⟨_,_,_,run,_,paid⟩ := p.entered
  have clean := clear run paid
  exact ⟨⟨⟨o.input,⟨none,o.start.run⟩,q.settle⟩,q.empty,q.extendMap,fun _ => q.detect,
    fun bad => (bad clean).elim⟩,clean⟩

theorem begun (p : Survey q) :
    ∃ W D T own, Begun p.before q.u q.f q.map (Placed q.u) W D T 402653184 150994944
      52428800 0 0 own p.first p.meter := by
  obtain ⟨state,clean⟩ := mapped p
  obtain ⟨_,_,one,two,three,paid⟩ := p.entered
  exact tables state clean o.start.fields.choices one two three paid

end RustM4.Sheet.SourceSheetMoves.Tables
