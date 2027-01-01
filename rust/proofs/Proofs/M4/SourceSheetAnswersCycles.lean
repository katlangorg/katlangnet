import Proofs.M4.SourceSheetAnswersDetect
import Proofs.M4.SourceBranchFrame

/-! Follow the same cycle modes as SourceBranchSweep, retaining completion
through endpoint, extent and namespace edits and marker retention. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {o : Opening} {f t : Facts}

private theorem Full.preserve {i a back} (h : Full o f)
    (write : Facts.edit f i = .ok (a,back)) (v : Summary)
    (same : v.complete = a.complete) : Full o (back v) :=
  fun j hit => (h j hit).revise write v (fun _ => same)

private theorem visits (s : scope.Scopes) (repeated : Bool) :
    ∀ path x q marks mode, Full o x →
      Returns (fun p => Full o p.1) (visit_loop1 path s x q marks mode repeated) := by
  apply visit_loop1.fixpoint_induct s repeated
    (motive := fun loop => ∀ path x q marks mode, Full o x →
      Returns (fun p => Full o p.1) (loop path x q marks mode))
  · frame_admissible
  · intro loop ih path x q marks mode h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some item =>
      obtain ⟨id,member⟩ := item
      obtain ⟨_,_,run⟩ := returned run
      cases repeated with
      | false => exact ih j _ _ _ _ h _ run
      | true =>
        cases mode with
        | Target | Surface | Direct =>
          obtain ⟨⟨_,_⟩,write,run⟩ := returned run
          obtain ⟨_,_,run⟩ := returned run
          exact ih j _ _ _ _ (h.preserve write _ (by rfl)) _ run
        | Receiver =>
          obtain ⟨⟨_,_⟩,write,run⟩ := returned run
          obtain ⟨y,step,run⟩ := returned run
          have indexed : Full o y := by
            split at step
            · obtain ⟨⟨_,_⟩,flag,step⟩ := returned step
              cases Result.ok_injective step
              exact (h.preserve write _ (by rfl)).preserve flag _ (by rfl)
            cases Result.ok_injective step
            exact h.preserve write _ (by rfl)
          obtain ⟨_,_,run⟩ := returned run
          exact ih j _ _ _ _ indexed _ run
        | DirectReceiver =>
          cases member with
          | false => exact ih j _ _ _ _ h _ run
          | true =>
            obtain ⟨⟨_,_⟩,write,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            exact ih j _ _ _ _ (h.preserve write _ (by rfl)) _ run

private theorem Full.visit {g s q marks id mode u v} (h : Full o f)
    (run : solve.visit g s f q marks id mode = .ok (t,u,v)) : Full o t := by
  rw [solve.visit] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact visits s _ _ f q _ mode h (t,u,v) run

private theorem colours (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) (mode : solve.Path) :
    ∀ it x q ms, Full o x → Returns (fun p => Full o p.1)
      (cycles_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q mode ms) := by
  apply cycles_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 mode
    (motive := fun loop => ∀ it x q ms, Full o x →
      Returns (fun p => Full o p.1) (loop it x q ms))
  · frame_admissible
  · intro loop ih it x q ms h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨flag,_,run⟩ := returned run
      cases flag with
      | false => exact ih j _ _ _ h _ run
      | true =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
        exact ih j _ _ _ (h.visit step) _ run

theorem Full.cycled (g : graph.Graph) (s : scope.Scopes) (x : Facts) (q : Queue) (mode : solve.Path) :
    Full o x → Returns (fun p => Full o p.1) (cycles g s x q mode) := by
  intro h p run
  rw [cycles] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact colours g _ _ _ _ _ _ _ _ _ _ _ _ _ mode _ _ _ _ h p run

private theorem markers (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it l x q, Full o x → Returns (fun p => Full o p.2.1)
      (Layers.keep_markers_loop it l g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q) := by
  apply Layers.keep_markers_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it l x q, Full o x →
      Returns (fun p => Full o p.2.1) (loop it l x q))
  · frame_admissible
  · intro loop ih it l x q h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨flag,_,run⟩ := returned run
      cases flag with
      | false => exact ih j l x q h _ run
      | true =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        obtain ⟨_,mark,run⟩ := returned run
        cases Result.ok_injective mark
        obtain ⟨_,_,run⟩ := returned run
        refine ih j _ _ _ ?_ _ run
        exact h.preserve write _ rfl

theorem Full.retained (g : graph.Graph) (l : Layers) (s : scope.Scopes) (x : Facts) (q : Queue) :
    Full o x → Returns (fun p => Full o p.2.1) (Layers.keep_markers l g s x q) := by
  intro h p run
  rw [Layers.keep_markers] at run
  obtain ⟨_,_,run⟩ := returned run
  exact markers g _ _ _ _ _ _ _ _ _ _ _ _ _ _ l _ q h p run

end RustM4.Sheet.SourceSheetAnswers
