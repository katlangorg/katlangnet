import Proofs.M4.OpenChecks

/-! Each exit from the open list runs its own extracted pair of
loops. The first copies the normalized targets to the destination.
The second validates the copied suffix. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations.opens

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

def Copies (w : Driver.SourceFile) (d : raw.Document)
    (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
      parser.declarations.Declarations → parser.Stack → Option raw.Node →
      raw.Bundle → raw.Bundle → Result Components) : Prop :=
  ∀ b dest i r t v c s o, SavedParts w d ⟨r,t,v,c,s,o⟩ (f i r t v c s o b dest)

theorem copied_targets :
    Copies w d Parser.more_targets_loop0 ∧
    Copies w d Parser.more_targets_loop2 ∧
    Copies w d Parser.more_targets_loop4 ∧
    Copies w d Parser.more_targets_loop6 ∧
    Copies w d Parser.more_targets_loop9 ∧
    Copies w d Parser.more_targets_loop11 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro b dest
    first
    | apply Parser.more_targets_loop0.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, SavedParts w d ⟨r,t,v,c,s,o⟩ (loop i r t v c s o))
    | apply Parser.more_targets_loop2.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, SavedParts w d ⟨r,t,v,c,s,o⟩ (loop i r t v c s o))
    | apply Parser.more_targets_loop4.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, SavedParts w d ⟨r,t,v,c,s,o⟩ (loop i r t v c s o))
    | apply Parser.more_targets_loop6.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, SavedParts w d ⟨r,t,v,c,s,o⟩ (loop i r t v c s o))
    | apply Parser.more_targets_loop9.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, SavedParts w d ⟨r,t,v,c,s,o⟩ (loop i r t v c s o))
    | apply Parser.more_targets_loop11.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, SavedParts w d ⟨r,t,v,c,s,o⟩ (loop i r t v c s o))
    · frame_admissible
    intro loop ih i r t v c s o out run ok
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact ok
    obtain ⟨⟨_,u⟩,normalize,run⟩ := returned run
    obtain ⟨a,put,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    have mid := ok.normalize_open normalize
    exact ih j u.input a u.numbers u.declarations u.stack u.result out run
      (mid.arena (mid.entries.put put))

def Checks (w : Driver.SourceFile) (d : raw.Document)
    (f : Usize → parser.Parser → Slice U16 → raw.Bundle → Result Components) : Prop :=
  ∀ text dest j p, SavedParts w d p (f j p text dest)

theorem checked_targets :
    Checks w d Parser.more_targets_loop1 ∧
    Checks w d Parser.more_targets_loop3 ∧
    Checks w d Parser.more_targets_loop5 ∧
    Checks w d Parser.more_targets_loop7 ∧
    Checks w d Parser.more_targets_loop10 ∧
    Checks w d Parser.more_targets_loop12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro text dest
    first
    | apply Parser.more_targets_loop1.fixpoint_induct text dest
        (motive := fun loop => ∀ j p, SavedParts w d p (loop j p))
    | apply Parser.more_targets_loop3.fixpoint_induct text dest
        (motive := fun loop => ∀ j p, SavedParts w d p (loop j p))
    | apply Parser.more_targets_loop5.fixpoint_induct text dest
        (motive := fun loop => ∀ j p, SavedParts w d p (loop j p))
    | apply Parser.more_targets_loop7.fixpoint_induct text dest
        (motive := fun loop => ∀ j p, SavedParts w d p (loop j p))
    | apply Parser.more_targets_loop10.fixpoint_induct text dest
        (motive := fun loop => ∀ j p, SavedParts w d p (loop j p))
    | apply Parser.more_targets_loop12.fixpoint_induct text dest
        (motive := fun loop => ∀ j p, SavedParts w d p (loop j p))
    · frame_admissible
    intro loop ih j p out run ok
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact ok
    obtain ⟨u,check,run⟩ := returned run
    obtain ⟨k,_,run⟩ := returned run
    exact ih k u out run (ok.check_target check)

theorem open_stars : ∀ r, SameTape.Saved w r (Parser.more_targets_loop8 r) := by
  apply Parser.more_targets_loop8.fixpoint_induct
    (motive := fun loop => ∀ r, SameTape.Saved w r (loop r))
  · frame_admissible
  intro loop ih r s run old
  dsimp only at run
  obtain ⟨star,_,run⟩ := returned run
  cases star
  · cases Result.ok_injective run;exact old
  obtain ⟨⟨_,q⟩,take,run⟩ := returned run
  exact ih q s run (old.advance take).2

end RustM4.ParserRoom.Safe
