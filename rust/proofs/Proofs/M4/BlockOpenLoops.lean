import Proofs.M4.BlockOpen

/-! The copied targets all go to the open bundle of an existing
scope. While paths are rebuilt the destination remains an open bundle. -/

namespace RustM4.ParserRoom.Blocks.Path

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

abbrev Into (a : raw.Tree) (s : Stack) (dest : raw.Bundle) (m : Result Safe.Components) :=
  Returns (fun out => ∀ scope ∈ a.bodies.val, scope.opens = dest →
    Fixed a s (Safe.assembled out).tree (Safe.assembled out).stack) m

def Copies (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result Safe.Components) :=
  ∀ b dest i r t v c s o, Into t s dest (f i r t v c s o b dest)

theorem copied_targets :
    Copies opens.Parser.more_targets_loop0 ∧
    Copies opens.Parser.more_targets_loop2 ∧
    Copies opens.Parser.more_targets_loop4 ∧
    Copies opens.Parser.more_targets_loop6 ∧
    Copies opens.Parser.more_targets_loop9 ∧
    Copies opens.Parser.more_targets_loop11 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro b dest
    first
    | apply opens.Parser.more_targets_loop0.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s dest (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop2.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s dest (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop4.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s dest (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop6.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s dest (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop9.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s dest (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop11.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s dest (loop i r t v c s o))
    · frame_admissible
    intro loop ih i r t v c s o out run scope mem destEq
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Fixed.refl _ _
    obtain ⟨⟨_,u⟩,normalize,run⟩ := returned run
    obtain ⟨a,push,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    have mid : Fixed t s u.tree u.stack := normalize_open _ _ _ normalize
    have valid : scope ∈ u.tree.bodies.val := by rw [mid.scopes];exact mem
    have write := (put push).writes
    have move : Fixed u.tree u.stack a u.stack :=
      ⟨write.opened ⟨scope,valid,congrArg UScalar.val destEq⟩,write.bodies,rfl⟩
    exact (mid.trans move).trans (ih j u.input a u.numbers u.declarations u.stack u.result out run
      scope (by rw [move.scopes];exact valid) destEq)

def Checks (f : Usize → Parser → Slice U16 → raw.Bundle → Result Safe.Components) :=
  ∀ text dest j (p : Parser), Stays p.tree p.stack (f j p text dest)

theorem checked_targets :
    Checks opens.Parser.more_targets_loop1 ∧
    Checks opens.Parser.more_targets_loop3 ∧
    Checks opens.Parser.more_targets_loop5 ∧
    Checks opens.Parser.more_targets_loop7 ∧
    Checks opens.Parser.more_targets_loop10 ∧
    Checks opens.Parser.more_targets_loop12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro text dest
    first
    | apply opens.Parser.more_targets_loop1.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop3.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop5.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop7.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop10.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop12.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.stack (loop j p))
    · frame_admissible
    intro loop ih j p out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Fixed.refl _ _
    obtain ⟨u,check,run⟩ := returned run
    obtain ⟨k,_,run⟩ := returned run
    exact Fixed.trans (check_target p text _ _ check) (ih k u out run)

end RustM4.ParserRoom.Blocks.Path
