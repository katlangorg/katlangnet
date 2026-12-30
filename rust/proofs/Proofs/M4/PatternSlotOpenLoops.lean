import Proofs.M4.PatternSlotOpen

/-! Both passes over an open list preserve pending group addresses. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

open declarations

def Copies (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result Safe.Components) :=
  ∀ b dest i r t v c s o, Balanced t s (f i r t v c s o b dest)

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
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop2.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop4.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop6.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop9.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop11.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    · frame_admissible
    intro loop ih i r t v c s o out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Stage.refl _ _
    obtain ⟨⟨_,u⟩,normalize,run⟩ := returned run
    obtain ⟨a,push,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    have mid : Funded t s u.tree u.stack := normalize_open _ _ _ normalize
    exact mid.trans (Stage.trans ((put push).flow _)
      (ih j u.input a u.numbers u.declarations u.stack u.result out run))

def Checks (f : Usize → Parser → Slice U16 → raw.Bundle → Result Safe.Components) :=
  ∀ text dest j (p : Parser), Balanced p.tree p.stack (f j p text dest)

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
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop3.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop5.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop7.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop10.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop12.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    · frame_admissible
    intro loop ih j p out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Stage.refl _ _
    obtain ⟨u,check,run⟩ := returned run
    obtain ⟨k,_,run⟩ := returned run
    exact Stage.trans (check_target p text _ _ check) (ih k u out run)

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open declarations

def Copies (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result Safe.Components) :=
  ∀ b dest i r t v c s o, Stays t s (f i r t v c s o b dest)

theorem copied_targets :
    Copies opens.Parser.more_targets_loop0 ∧
    Copies opens.Parser.more_targets_loop2 ∧
    Copies opens.Parser.more_targets_loop4 ∧
    Copies opens.Parser.more_targets_loop6 ∧
    Copies opens.Parser.more_targets_loop9 ∧
    Copies opens.Parser.more_targets_loop11 := by
  obtain ⟨a,b,c,d,e,f⟩ := Claims.Pass.copied_targets
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro src dest i r t v table stack result out get
    first
    | exact (a src dest i r t v table stack result out get).toFlow
    | exact (b src dest i r t v table stack result out get).toFlow
    | exact (c src dest i r t v table stack result out get).toFlow
    | exact (d src dest i r t v table stack result out get).toFlow
    | exact (e src dest i r t v table stack result out get).toFlow
    | exact (f src dest i r t v table stack result out get).toFlow

def Checks (f : Usize → Parser → Slice U16 → raw.Bundle → Result Safe.Components) :=
  ∀ text dest j (p : Parser), Stays p.tree p.stack (f j p text dest)

theorem checked_targets :
    Checks opens.Parser.more_targets_loop1 ∧
    Checks opens.Parser.more_targets_loop3 ∧
    Checks opens.Parser.more_targets_loop5 ∧
    Checks opens.Parser.more_targets_loop7 ∧
    Checks opens.Parser.more_targets_loop10 ∧
    Checks opens.Parser.more_targets_loop12 := by
  obtain ⟨a,b,c,d,e,f⟩ := Claims.Pass.checked_targets
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro text dest j p out get
    first
    | exact (a text dest j p out get).toFlow
    | exact (b text dest j p out get).toFlow
    | exact (c text dest j p out get).toFlow
    | exact (d text dest j p out get).toFlow
    | exact (e text dest j p out get).toFlow
    | exact (f text dest j p out get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
