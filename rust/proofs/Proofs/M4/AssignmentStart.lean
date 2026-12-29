import Proofs.M4.BodyState

/-! Each assignment target stores the name obtained from the reader
after skipping its collecting markers. The right-hand side and the
pending declaration save the same newly allocated row offset. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations.assignments

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

private theorem markers :
    (∀ r, SameTape.Saved w r (Parser.assignment_target_loop0 r)) ∧
    (∀ r, SameTape.Saved w r (Parser.assignment_target_loop1 r)) := by
  constructor
  all_goals
    first
    | apply Parser.assignment_target_loop0.fixpoint_induct
        (motive := fun loop => ∀ r, SameTape.Saved w r (loop r))
    | apply Parser.assignment_target_loop1.fixpoint_induct
        (motive := fun loop => ∀ r, SameTape.Saved w r (loop r))
    · frame_admissible
    intro loop ih r s run old
    dsimp only at run
    obtain ⟨star,_,run⟩ := returned run
    cases star
    · cases Result.ok_injective run;exact old
    obtain ⟨⟨_,q⟩,take,run⟩ := returned run
    exact ih q s run (old.advance take).2

theorem assignment_target {text x} (ok : Safe w d p)
    (run : Parser.assignment_target p text = .ok (x,q)) :
    Safe w d q ∧ Words.Within w.text x.name := by
  rw [Parser.assignment_target] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,skip,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨tok,tape⟩ := (markers.1 _ _ skip ok.tape).advance take
  obtain ⟨⟨r,_⟩,choose,run⟩ := returned run
  have valid : SameTape w r := by
    split at choose
    · obtain ⟨attached,_,choose⟩ := returned choose
      cases attached
      · obtain ⟨_,_,choose⟩ := returned choose
        obtain ⟨_,err,choose⟩ := returned choose
        cases Result.ok_injective choose
        exact tape.error err
      cases Result.ok_injective choose;exact tape
    obtain ⟨_,adjust,choose⟩ := returned choose
    cases Result.ok_injective choose
    split at adjust
    · obtain ⟨_,_,adjust⟩ := returned adjust
      exact tape.error adjust
    cases Result.ok_injective adjust;exact tape
  obtain ⟨_,bindName,run⟩ := returned run
  have mid := valid.binding bindName
  obtain ⟨star,_,run⟩ := returned run
  cases star
  · cases Result.ok_injective run;exact ⟨ok.input mid,tok.source⟩
  obtain ⟨⟨_,_⟩,move,run⟩ := returned run
  obtain ⟨_,more,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,err,run⟩ := returned run
  cases Result.ok_injective run
  have last := markers.2 _ _ more (mid.advance move).2
  exact ⟨ok.input (last.error err),tok.source⟩

private theorem targets (text id) : ∀ r t v c s o,
    SavedParts w d ⟨r,t,v,c,s,o⟩ (Parser.assignment_loop r t v c s o text id) := by
  apply Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v c s o, SavedParts w d ⟨r,t,v,c,s,o⟩ (loop r t v c s o))
  · frame_admissible
  intro loop ih r t v c s o out run ok
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run;exact ok
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨⟨_,u⟩,read,run⟩ := returned run
  obtain ⟨a,push,run⟩ := returned run
  obtain ⟨mid,inside⟩ := (ok.input (ok.tape.advance take).2).assignment_target read
  exact ih u.input a u.numbers u.declarations u.stack u.result out run
    (mid.arena (mid.entries.push_pattern push inside))

theorem assignment {text scope} (ok : Safe w d p)
    (run : Parser.assignment p text scope = .ok q) : Safe w d q := by
  rw [Parser.assignment] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,_⟩,alloc,run⟩ := returned run
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  obtain ⟨_,put,run⟩ := returned run
  obtain ⟨mid,inside⟩ := (ok.arena (ok.entries.parameters alloc).1).assignment_target read
  obtain ⟨⟨r,t,v,c,s,o⟩,loop,run⟩ := returned run
  have state : Safe w d ⟨r,t,v,c,s,o⟩ :=
    targets text id _ _ _ _ _ _ _ loop (mid.arena (mid.entries.push_pattern put inside))
  obtain ⟨⟨_,group⟩,_,run⟩ := returned run
  obtain ⟨u,adjust,run⟩ := returned run
  have valid : SameTape w u := by
    cases group
    · cases Result.ok_injective adjust;exact state.tape
    obtain ⟨_,_,adjust⟩ := returned adjust
    exact state.tape.error adjust
  obtain ⟨_,expect,run⟩ := returned run
  obtain ⟨⟨_,_⟩,rows,run⟩ := returned run
  obtain ⟨_,plan,run⟩ := returned run
  obtain ⟨entries,small⟩ := state.entries.bundle rows
  have before := (state.input (valid.expect expect)).arena entries
  exact (before.plan plan small).push run small

end RustM4.ParserRoom.Safe
