import Proofs.M4.AssignmentStart
import Proofs.M4.OpenNormalization

/-! Duplicate target reporting updates the catalog. Recovering a
second collector changes only the binder kind. Both operations keep
all earlier spellings usable by lowering. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations.assignments

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

private theorem existing {t i j x} (ok : Entries w.text d t)
    (read : Tree.binding_at t i j = .ok x) : Words.Within w.text x.name := by
  rw [Tree.binding_at] at read
  obtain ⟨pat,get,read⟩ := returned read
  have inside := ok.pattern get
  cases pat
  case Bind => cases Result.ok_injective read;exact inside
  all_goals simp at read

private theorem restore (id n) : ∀ t first excess i,
    Returns (fun out => Entries w.text d t → Entries w.text d out.1)
      (Parser.recover_targets_loop t id n first excess i) := by
  apply Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i,
      Returns (fun out => Entries w.text d t → Entries w.text d out.1) (loop t first excess i))
  · frame_admissible
  intro loop ih t first excess i out run ok
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨item,read,run⟩ := returned run
  obtain ⟨⟨a,pos,b⟩,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  apply ih a pos b j out run
  cases k : item.binder <;> rw [k] at adjust
  case Collect =>
    cases first
    · obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust;exact ok
    obtain ⟨_,write,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact ok.rebind write (existing (w := w) (x := item) ok read)
  all_goals cases Result.ok_injective adjust;exact ok

theorem recover_targets {id b} (ok : Safe w d p)
    (run : Parser.recover_targets p id = .ok (b,q)) : Safe w d q := by
  rw [Parser.recover_targets] at run
  obtain ⟨n,_,run⟩ := returned run
  obtain ⟨⟨t,first,excess⟩,loop,run⟩ := returned run
  have mid := ok.arena (restore (w := w) id n _ _ _ _ _ loop ok.entries)
  obtain ⟨⟨_,_⟩,adjust,run⟩ := returned run
  cases Result.ok_injective run
  cases excess
  · cases Result.ok_injective adjust;exact mid
  obtain ⟨_,move,adjust⟩ := returned adjust
  cases Result.ok_injective adjust
  cases first
  · cases Result.ok_injective move;exact mid
  exact mid.input (ok.tape.error move)

private theorem add_bindings (text table id) : ∀ p names distinct i,
    Kept w d p (Parser.add_targets_loop p text table id names distinct i) := by
  apply Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ p names distinct i, Kept w d p (loop p names distinct i))
  · frame_admissible
  intro loop ih p names distinct i out run ok
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨⟨_,fresh⟩,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨slot,back⟩,_,run⟩ := returned run
  obtain ⟨⟨r,next⟩,adjust,run⟩ := returned run
  have tape : SameTape w r := by
    split at adjust
    · obtain ⟨_,err,adjust⟩ := returned adjust
      cases Result.ok_injective adjust
      exact ok.tape.error err
    obtain ⟨_,move,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    split at move
    · exact ok.tape.error move
    cases Result.ok_injective move;exact ok.tape
  obtain ⟨j,_,run⟩ := returned run
  exact ih {p with input := r, declarations := back {slot with property := true}}
    next (distinct && fresh) j out run (ok.input tape).declarations

theorem add_targets {text table id b} (ok : Safe w d p)
    (run : Parser.add_targets p text table id = .ok (b,q)) : Safe w d q := by
  rw [Parser.add_targets] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact add_bindings text table id _ _ _ _ _ loop ok

theorem finish_assignment {text} {a : Assignment} (ok : Safe w d p)
    (run : Parser.finish_assignment p text a = .ok q)
    (small : a.rows.val < Usize.max) : Safe w d q := by
  rw [Parser.finish_assignment] at run
  obtain ⟨⟨collects,_⟩,recover,run⟩ := returned run
  obtain ⟨written,_,run⟩ := returned run
  obtain ⟨⟨distinct,_⟩,add,run⟩ := returned run
  have mid := (ok.recover_targets recover).add_targets add
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,body,run⟩ := returned run
  obtain ⟨_,decl,run⟩ := returned run
  have state := mid.arena ((mid.entries.body body small).declare decl)
  cases written
  · cases Result.ok_injective run;exact state.declarations
  cases distinct
  · cases Result.ok_injective run;exact state.declarations
  obtain ⟨count,_,run⟩ := returned run
  cases count
  · cases Result.ok_injective run;exact state.declarations
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isFalse =>
    cases collects
    case true => cases Result.ok_injective run;exact state.declarations
    simp only [Bool.false_eq_true,↓reduceIte] at run
    split at run
    case isFalse => cases Result.ok_injective run;exact state.declarations
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,warn,run⟩ := returned run
    cases Result.ok_injective run
    exact (state.input (mid.tape.warn warn)).declarations

end RustM4.ParserRoom.Safe
