import Proofs.M4.SourceSheetProgramsScan
import Proofs.M4.SourceSheetProgramsSource

/-! The loaded program of an accepted worksheet. Its scene sits at body
zero and the scan for modules found nothing to report. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Access.Root

variable {g h : graph.Graph} {k : graph.Name} {n : graph.Node} {B : graph.Instance → Prop}

private theorem quiet {key o} (apart : key ≠ k) (tame : Tame g k n)
    (run : modules.directive g key n = .ok o) : o = none := by
  rw [modules.directive] at run
  obtain ⟨e,read,run⟩ := returned run
  have get := (Admit.expr_iff ..).mp read
  cases tame with
  | leaf at_ flat =>
    cases Option.some.inj (get.symm.trans at_)
    generalize e.term = t at run flat
    cases flat <;> exact (Result.ok_injective run).symm
  | call at_ eq callee _ _ =>
    cases Option.some.inj (get.symm.trans at_)
    obtain ⟨y,found,word⟩ := callee
    simp only [eq,(Admit.expr_iff ..).mpr found,bind_ok,word,Ne.symm apart,↓reduceIte] at run
    exact (Result.ok_injective run).symm
  | spread at_ eq _ =>
    cases Option.some.inj (get.symm.trans at_)
    rw [eq] at run
    exact (Result.ok_injective run).symm

private theorem loop {key} (calm : Calm g k B) (apart : key ≠ k) :
    ∀ (r : reports.Reports) (c : modules.Walk) (found : Bool), Held (Visiting g k B) c.work →
      Returns (fun out => out = (found,r)) (modules.unavailable_loop g r key c found) := by
  apply modules.unavailable_loop.fixpoint_induct g key
    (motive := fun loop => ∀ (r : reports.Reports) (c : modules.Walk) (found : Bool),
      Held (Visiting g k B) c.work → Returns (fun out => out = (found,r)) (loop r c found))
  · frame_admissible
  · intro loop ih r c found held out run
    dsimp only at run
    obtain ⟨⟨o,p⟩,pop,run⟩ := returned run
    obtain ⟨safe,rest⟩ := held.pop pop
    cases o with
    | none => exact (Result.ok_injective run).symm
    | some v =>
      obtain ⟨⟨m,c'⟩,act,run⟩ := returned run
      obtain ⟨tame,next⟩ := scan_step calm (c := {c with work := p}) rest (safe v rfl) act
      cases m with
      | none => exact ih r c' found next out run
      | some n =>
        obtain ⟨o,test,run⟩ := returned run
        cases quiet apart (tame n rfl) test
        exact ih r c' found next out run

theorem unavailable {q : prelude.Prelude} {root r out p} (calm : Calm g k B)
    (name_ : graph.Graph.property g q.directive = .ok p) (apart : p.name ≠ k) (hit : B root)
    (run : modules.unavailable g (some root) q r = .ok out) : out = (false,r) := by
  rw [modules.unavailable,name_,bind_ok] at run
  obtain ⟨c,start,run⟩ := returned run
  refine loop calm apart r c false ?_ out run
  rw [modules.Walk.new] at start
  obtain ⟨_,new,start⟩ := returned start
  obtain ⟨_,push,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  exact (Held.new new).push (.body hit) push

end RustM4.Sheet.SourceSheetPrograms
