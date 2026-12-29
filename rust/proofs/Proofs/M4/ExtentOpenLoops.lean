import Proofs.M4.ExtentDestination
import Proofs.M4.ExtentOpen

/-! All six continuations of a completed open copy the same
source list in order. Checking the result may report further
problems, without changing either row table. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Path

open declarations

abbrev Into (a : raw.Tree) (s : parser.Stack) (src dest : raw.Bundle) (i : Usize)
    (m : Result ParserRoom.Safe.Components) :=
  Returns (fun out => ∀ scope ∈ a.bodies.val, scope.opens = dest →
    dest.val ≠ src.val → Room a s src i →
    Idle (ParserRoom.Safe.assembled out).tree (ParserRoom.Safe.assembled out).stack) m

def Copies (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → parser.Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result ParserRoom.Safe.Components) :=
  ∀ b dest i r t v c s o, Into t s b dest i (f i r t v c s o b dest)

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
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop2.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop4.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop6.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop9.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop11.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    · frame_admissible
    intro loop ih i r t v c s o out run scope mem destEq diff h
    dsimp only at run
    obtain ⟨item,read,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact h.done
    obtain ⟨⟨_,u⟩,normalize,run⟩ := returned run
    obtain ⟨a,push,run⟩ := returned run
    obtain ⟨j,inc,run⟩ := returned run
    have mid : Fixed t s u.tree u.stack := normalize_open _ _ _ normalize
    have valid : scope ∈ u.tree.bodies.val := by rw [mid.scopes];exact mem
    obtain ⟨low,one⟩ := Extent.advance read inc
    have before : i.val < width u.tree b.val := by simpa only [width,mid.bundles] using low
    have ready := (h.move mid).copy before one push diff ⟨_,valid,destEq⟩
    exact ih j u.input a u.numbers u.declarations u.stack u.result out run
      scope (by rw [(Blocks.put push).unaltered];exact valid) destEq diff ready

def Checks (f : Usize → Parser → Slice U16 → raw.Bundle → Result ParserRoom.Safe.Components) :=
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

end Path

end RustM4.ParserRoom.Extent
