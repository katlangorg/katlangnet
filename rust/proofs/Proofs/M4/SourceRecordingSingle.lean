import Proofs.M4.SourceRecordingLone
import Proofs.M4.SourceRecordingDepth

/-! The row that a settled summary names is a recorded expression below its
grace markers, so no part below it lies below itself. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Structural Ownership Access.Root
open SourceAdmission.SourceBranches SourceScheduledSettlement
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Ended ended marker_kept)
open katlang_kernel.«structure» (Facts Summary lone_row)

variable {P : graph.Node → Prop} {g : graph.Graph} {s : scope.Scopes} {f x : «structure».Facts}
  {l : Loaded} {a : Analysis}

set_option maxHeartbeats 800000 in
private theorem new_row {i : graph.Instance} {x : Summary} (run : Summary.new g s i = .ok x) :
    lone_row g s i = .ok x.row := by
  unfold Summary.new at run
  obtain ⟨_,row,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · rw [(marker_kept run).1]
      exact row
    · cases Result.ok_injective run
      exact row
  · cases Result.ok_injective run
    exact row

private theorem opened_rows (from_ : ∀ i n, lone_row g s i = .ok (some n) → P n) :
    ∀ v : alloc.vec.Vec Summary, (∀ x ∈ v.val, ∀ n, x.row = some n → P n) →
      Returns (fun p => ∀ x ∈ p.1.val, ∀ n, x.row = some n → P n) (Facts.extend_loop0 v g s) := by
  apply Facts.extend_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ v, (∀ x ∈ v.val, ∀ n, x.row = some n → P n) →
      Returns (fun p => ∀ x ∈ p.1.val, ∀ n, x.row = some n → P n) (loop v))
  · frame_admissible
  intro loop ih v h p run
  dsimp only at run
  split at run
  · obtain ⟨x,made,run⟩ := returned run
    obtain ⟨w,push,run⟩ := returned run
    refine ih w ?_ _ run
    rw [Access.Root.appended push]
    intro y hit n eq
    rcases List.mem_append.mp hit with hit | hit
    · exact h y hit n eq
    · cases List.mem_singleton.mp hit
      exact from_ _ n (eq ▸ new_row made)
  · cases Result.ok_injective run
    exact h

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

private theorem no_rows {p : prelude.Prelude} (start : Facts.empty p = .ok x) :
    x.summaries.val = [] := List.length_eq_zero_iff.mp (Lookup.Census.Keys.fresh start).size

/-- The first extension takes each row from the level of its body. -/
private theorem first_rows {p : prelude.Prelude} (start : Facts.empty p = .ok x)
    (from_ : ∀ i n, lone_row g s i = .ok (some n) → P n) :
    Returns (Lone P) (Facts.extend x g s) := by
  intro y call
  have empty := no_rows start
  have zero : alloc.vec.Vec.len x.summaries = 0#usize := UScalar.eq_of_val_eq (by simp [empty])
  rw [Facts.extend] at call
  obtain ⟨⟨v,_,_,_,_,_,_,_,_,_⟩,rows,call⟩ := returned call
  have all := opened_rows from_ x.summaries (by simp [empty]) _ rows
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  simp only [zero,ite_true] at call
  obtain ⟨_,both,call⟩ := returned call
  obtain ⟨_,top,math⟩ := returned both
  obtain ⟨_,_,call⟩ := returned call
  have same := (enrolled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call).trans
    ((published_laid math).summaries.trans (published_laid top).summaries)
  unfold Lone
  rw [same]
  exact all

private theorem saved_layers {l : Loaded} {m reason a old}
    (made : «structure».solve.Layers.new l.prelude = .ok l.deferred.layers)
    (opened : Absent.Opened l m reason a old) : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
  rw [«structure».solve.Layers.new,opened.facts,bind_ok] at made
  rw [opened.saved]
  exact (Result.ok_injective made).symm

/-- A settlement keeps the rows that the first extension reads from the levels. -/
theorem settled_rows {k m} (state : Schedule.Settled l a s f k m)
    (from_ : ∀ i n, lone_row a.program a.scopes i = .ok (some n) → P n) : Lone P f := by
  have actions := Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  have layers : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
    obtain ⟨single,_,live⟩ := actions.documents
    obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,load,image,_,active⟩ := input
    obtain ⟨_,_,_,_,opened',again,_⟩ :=
      SourceScheduledEntry.opened single.single live fit legal parse (by simp [root]) load image
        active
    cases Result.ok_injective (again.symm.trans start)
    exact saved_layers (Idle.settings load).2 opened'
  rw [layers] at call
  have fresh := (opened start).2.1
  exact settle_rows (fun x hit => by simp [no_rows fresh] at hit) (first_rows fresh from_) _ call

/-- The expression below the grace markers of a finite one is finite. -/
private theorem plain_grounded (g : graph.Graph) : ∀ n, Grounded g (.Expr n) →
    Returns (fun m => Grounded g (.Expr m)) («structure».plain_loop g n) := by
  apply «structure».plain_loop.fixpoint_induct g
    (motive := fun loop => ∀ n, Grounded g (.Expr n) →
      Returns (fun m => Grounded g (.Expr m)) (loop n))
  · frame_admissible
  intro loop ih n G m run
  dsimp only at run
  obtain ⟨e,read,run⟩ := returned run
  obtain ⟨e',es,read',parts,below,_⟩ := G.expr
  cases Option.some.inj (((Admit.expr_iff ..).mp read).symm.trans read')
  cases term : e.term <;> simp only [term] at run parts <;>
    try (cases Result.ok_injective run; exact G)
  cases parts
  exact ih _ (below _ (.head _)) m run

private theorem lone_written {i : graph.Instance} {n : graph.Node}
    (run : lone_row g s i = .ok (some n)) :
    ∃ x r, s.levels.val[i.val]? = some x ∧ r ∈ x.written.val ∧
      «structure».plain g r.value = .ok n := by
  rw [lone_row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨x,level,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  cases b with
  | false => simp at run
  | true =>
    obtain ⟨b1,_,run⟩ := returned run
    cases b1 with
    | true => simp at run
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at run
      split at run
      · simp at run
      split at run
      · simp at run
      obtain ⟨o,get,run⟩ := returned run
      cases o with
      | none => simp at run
      | some row =>
        obtain ⟨_,plain,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        split at run
        · cases Result.ok_injective run
          have at_ : x.written.val[0]? = some row := by simpa [RustM4.fetch,deref_val] using get
          exact ⟨x,row,(SourceScheduledTables.level_iff _).mp level,List.mem_of_getElem? at_,plain⟩
        simp at run

/-- Every row of a clean settlement is finite in the loaded program. -/
theorem settled_grounded (narrow : NarrowRoom) (few : FallbackRoom) {k m}
    (state : Schedule.Settled l a s f k m) (clean : m.failure = none)
    (placed : ∀ x ∈ s.levels.val, ∀ r ∈ x.written.val, SourceSettling.Placed s r.value) :
    Lone (fun n => Grounded a.program (.Expr n)) f := by
  have last := ended narrow few state clean
  refine settled_rows state fun i n run => ?_
  obtain ⟨x,r,read,hit,plain⟩ := lone_written run
  have low : i.val < s.levels.val.length :=
    last.count ▸ (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨y,same,_,written,_⟩ := last.lists i.val _ (List.getElem?_eq_getElem low)
  cases Option.some.inj (read.symm.trans same)
  obtain ⟨v,mem,use⟩ := placed _ (List.getElem_mem low) r (written ▸ hit)
  exact plain_grounded _ _ ((recorded state).2 v mem _ use) _ plain

end RustM4.Configured.SourceRecording
