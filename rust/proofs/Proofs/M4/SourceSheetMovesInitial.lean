import Proofs.M4.SourceSheetMovesFixed
import Proofs.M4.SourceSheetMovesTour

/-! Initial summary flags come from the body at the push index.
The known prefix is empty, so enrollment never reinitializes one. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Configured.SourceScheduledSettlement (Reads)
open Configured.SourceScheduledReports (Stands)
open Configured.SourceLocating
open Configured.SourceScheduledRewriting (edited_at)

variable {g : graph.Graph} {f t : «structure».Facts} {i : graph.Instance} {x : Summary}

open Configured.SourceScheduledSettlement (published_laid census_laid)

variable {s : scope.Scopes}

set_option maxHeartbeats 800000 in
private theorem fresh (run : Summary.new g s i = .ok x) : Header g i x := by
  unfold Summary.new at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨a,body,run⟩ := returned run
  have read := (Admit.body_iff ..).mp body
  iterate 5 obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨b,kind,run⟩ := returned run
  obtain ⟨inferred,choose,run⟩ := returned run
  have inferred_iff : (a.kind = .Written → inferred = false) ∧
      (a.kind = .Inferred → a.assignment = none → inferred = true) := by
    constructor
    · intro eq
      rw [eq] at kind
      cases Result.ok_injective kind
      exact Result.ok_injective choose.symm
    intro eq none
    rw [eq] at kind
    cases Result.ok_injective kind
    simp [none] at choose
    exact choose
  have keep : x.inferred = inferred ∧ x.complete = (!inferred) ∧ x.inputs.val = [] := by
    dsimp only at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      split at run <;> cases Result.ok_injective run <;> exact ⟨rfl,rfl,rfl⟩
    cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl⟩
  intro y get
  cases Option.some.inj (get.symm.trans read)
  exact ⟨fun written => ⟨keep.1.trans (inferred_iff.1 written),
    by rw [keep.2.1,inferred_iff.1 written]; rfl,keep.2.2⟩,
    fun k e => keep.1.trans (inferred_iff.2 k e)⟩

private theorem extended : ∀ v, Headers g v →
    Returns (fun p => Headers g p.1) (Facts.extend_loop0 v g s) := by
  apply Facts.extend_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ v, Headers g v → Returns (fun p => Headers g p.1) (loop v))
  · frame_admissible
  intro loop ih v old p run
  dsimp only at run
  split at run
  · obtain ⟨y,new,run⟩ := returned run
    obtain ⟨w,push,run⟩ := returned run
    refine ih w ?_ _ run
    intro j z hit
    rw [Host.pushedAny push] at hit
    by_cases low : j.val < v.val.length
    · rw [List.getElem?_append_left low] at hit
      exact old _ _ hit
    have le := (List.getElem?_eq_some_iff.mp hit).choose
    simp only [List.length_append,List.length_singleton] at le
    have eq : j = alloc.vec.Vec.len v := UScalar.eq_of_val_eq (by simp; omega)
    rw [eq] at hit ⊢
    simp only [alloc.vec.Vec.len_val,List.getElem?_concat_length] at hit
    cases hit
    exact fresh new
  cases Result.ok_injective run
  exact old

private theorem enrolled (v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13) :
    ∀ it x, Returns (fun y : Facts => y.summaries = x.summaries)
      (Facts.extend_loop2 it x v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13
        0#usize) := by
  apply Facts.extend_loop2.fixpoint_induct v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11
      i3 i4 i5 i6 v12 v13 0#usize
    (motive := fun loop => ∀ it x, Returns (fun y : Facts => y.summaries = x.summaries) (loop it x))
  · frame_admissible
  intro loop ih it x y run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some id =>
    have first : ¬id < 0#usize := by simp [UScalar.lt_equiv]
    obtain ⟨_,init,run⟩ := returned run
    rw [ite_eq_right first] at init
    cases Result.ok_injective init
    obtain ⟨_,step,run⟩ := returned run
    obtain ⟨_,offers,run⟩ := returned run
    exact (ih _ _ _ run).trans ((published_laid offers).summaries.trans (census_laid step).summaries)

private theorem first {p : prelude.Prelude} (start : Facts.empty p = .ok f)
    (call : Facts.extend f g s = .ok t) : Headers g t.summaries := by
  have empty : f.summaries.val = [] :=
    List.length_eq_zero_iff.mp (Lookup.Census.Keys.fresh start).size
  have zero : alloc.vec.Vec.len f.summaries = 0#usize := UScalar.eq_of_val_eq (by simp [empty])
  rw [Facts.extend] at call
  obtain ⟨⟨v,_,_,_,_,_,_,_,_,_⟩,rows,call⟩ := returned call
  have all := extended f.summaries (by simp [Headers,empty]) _ rows
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  simp only [zero,ite_true] at call
  obtain ⟨_,both,call⟩ := returned call
  obtain ⟨_,top,math⟩ := returned both
  obtain ⟨_,_,call⟩ := returned call
  have same := (enrolled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call).trans
    ((published_laid math).summaries.trans (published_laid top).summaries)
  rw [same]
  exact all

open SourceSheetResolution Configured

theorem solved_headers {o : Opening} {v u f k b} (extend :
    Facts.extend o.s.facts o.s.program o.s.scopes = .ok v)
    (run : solve.run o.s.program o.s.scopes v o.s.deferred.layers o.s.meter = .ok (u,f,k,b)) :
    Headers o.l.program f.summaries := by
  have actions := SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  have reads := SourceReachedSettlement.input_reads o.input
  have begun := SourceScheduledSettlement.opening_state actions o.input o.start.run reads extend
  have init := o.start.fields.facts
  have first_ := first_lodged init extend begun.held.summaries begun.answers
  have seat : Seated o.s.program o.s.scopes := ⟨begun.ground.levels,by simp [begun.inferred]⟩
  obtain ⟨_,_,load,_⟩ := o.entry.acquired
  have saved := (Idle.settings load).2
  rw [Layers.new,init,bind_ok] at saved
  rw [o.start.fields.saved,← Result.ok_injective saved] at run
  rw [←o.start.fields.table]
  exact Guard.solve_headers (by rw [o.start.fields.table]; exact reads) extend first_ seat
    (first init extend) run

end RustM4.Sheet.SourceSheetMoves
