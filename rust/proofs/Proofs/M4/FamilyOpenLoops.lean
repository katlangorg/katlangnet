import Proofs.M4.FamilyOpen

/-! The six forms of target-list traversal preserve the active
family indices while expressions are being normalized. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

def Copies (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result Safe.Components) :=
  ∀ b dest i r t v (c : Declarations) s o, Stays t c.tables.val s (f i r t v c s o b dest)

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
        (motive := fun loop => ∀ i r t v (c : Declarations) s o, Stays t c.tables.val s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop2.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v (c : Declarations) s o, Stays t c.tables.val s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop4.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v (c : Declarations) s o, Stays t c.tables.val s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop6.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v (c : Declarations) s o, Stays t c.tables.val s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop9.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v (c : Declarations) s o, Stays t c.tables.val s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop11.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v (c : Declarations) s o, Stays t c.tables.val s (loop i r t v c s o))
    · frame_admissible
    intro loop ih i r t v c s o out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Flow.refl _ _ _
    obtain ⟨⟨_,u⟩,normalize,run⟩ := returned run
    obtain ⟨a,push,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    have mid : Flow t c.tables.val s u.tree u.declarations.tables.val u.stack := normalize_open _ _ _ normalize
    intro text ok
    exact ih j u.input a u.numbers u.declarations u.stack u.result out run ((mid ok).keep (put push))

def Checks (f : Usize → Parser → Slice U16 → raw.Bundle → Result Safe.Components) :=
  ∀ text dest j (p : Parser), Stays p.tree p.declarations.tables.val p.stack (f j p text dest)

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
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.declarations.tables.val p.stack (loop j p))
    | apply opens.Parser.more_targets_loop3.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.declarations.tables.val p.stack (loop j p))
    | apply opens.Parser.more_targets_loop5.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.declarations.tables.val p.stack (loop j p))
    | apply opens.Parser.more_targets_loop7.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.declarations.tables.val p.stack (loop j p))
    | apply opens.Parser.more_targets_loop10.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.declarations.tables.val p.stack (loop j p))
    | apply opens.Parser.more_targets_loop12.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays p.tree p.declarations.tables.val p.stack (loop j p))
    · frame_admissible
    intro loop ih j p out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Flow.refl _ _ _
    obtain ⟨u,check,run⟩ := returned run
    obtain ⟨k,_,run⟩ := returned run
    exact Flow.trans (check_target p text _ _ check) (ih k u out run)

end RustM4.ParserRoom.Registry.Pass
