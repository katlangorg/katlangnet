import Proofs.M4.BodyState

/-! The open-normalization pass traverses the actual dot path in
both directions. The rebuilt member spelling is taken from the old
raw form. Dropping Grace leaves the old nodes in the arena. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations.opens

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem open_error {reason n} (ok : Safe w d p)
    (run : Parser.open_error p reason n = .ok q) : Safe w d q := by
  rw [Parser.open_error] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,here,run⟩ := returned run
    cases Result.ok_injective run
    exact ok.input (ok.tape.here here)
  obtain ⟨_,err,run⟩ := returned run
  cases Result.ok_injective run
  exact ok.input (ok.tape.error err)

theorem ungrace {n i} (ok : Safe w d p)
    (run : Parser.ungrace p n = .ok (i,q)) : Safe w d q := by
  rw [Parser.ungrace] at run
  obtain ⟨e,_,run⟩ := returned run
  cases k : e.form <;> rw [k] at run
  case Grace =>
    obtain ⟨_,err,run⟩ := returned run
    cases Result.ok_injective run
    exact ok.open_error err
  all_goals cases Result.ok_injective run;exact ok

abbrev WithTail (α : Type) := reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
  parser.declarations.Declarations × parser.Stack × Option raw.Node × α

def beforeTail {α : Type} (out : WithTail α) : parser.Parser :=
  ⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2.1,out.2.2.2.2.2.1⟩

abbrev Kept {α : Type} (w : Driver.SourceFile) (d : raw.Document) (p : parser.Parser)
    (r : Result (WithTail α)) := Returns (fun out => Safe w d p → Safe w d (beforeTail out)) r

private theorem to_root : ∀ p path n, Kept w d p (Parser.normalize_open_loop0 p path n) := by
  apply Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ p path n, Kept w d p (loop p path n))
  · frame_admissible
  intro loop ih p path n out run ok
  dsimp only at run
  obtain ⟨e,_,run⟩ := returned run
  cases k : e.form <;> rw [k] at run
  case Dot receiver member args fallback =>
    obtain ⟨s,move,run⟩ := returned run
    obtain ⟨path1,_,run⟩ := returned run
    apply ih s path1 receiver out run
    cases args
    · cases Result.ok_injective move;exact ok
    exact ok.open_error move
  all_goals cases Result.ok_injective run;exact ok

private theorem from_root (path) : ∀ p n i,
    Returns (fun out => Safe w d p → Safe w d out.2) (Parser.normalize_open_loop1 p path n i) := by
  apply Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ p n i, Returns (fun out => Safe w d p → Safe w d out.2) (loop p n i))
  · frame_admissible
  intro loop ih p n i out run ok
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨j,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o
  · simp at run
  obtain ⟨e,read,run⟩ := returned run
  have valid := ok.entries.expr read
  cases k : e.form <;> rw [k] at run
  case Dot =>
    rw [k] at valid
    obtain ⟨⟨_,s⟩,strip,run⟩ := returned run
    obtain ⟨⟨m,a⟩,emit,run⟩ := returned run
    have mid := ok.ungrace strip
    have next := mid.entries.emit emit ⟨valid.1,by simp⟩
    exact ih {s with tree := a} m j out run (mid.arena next)
  all_goals simp at run

theorem normalize_open {n i} (ok : Safe w d p)
    (run : Parser.normalize_open p n = .ok (i,q)) : Safe w d q := by
  rw [Parser.normalize_open] at run
  obtain ⟨⟨_,_,_,_,_,_,path,_⟩,walk,run⟩ := returned run
  obtain ⟨⟨_,_⟩,strip,run⟩ := returned run
  have mid := (to_root _ _ _ _ walk ok).ungrace strip
  exact from_root path _ _ _ (i,q) run mid

end RustM4.ParserRoom.Safe
