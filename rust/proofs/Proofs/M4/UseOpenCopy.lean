import Proofs.M4.UseOpenRoot
import Proofs.M4.UseCopy

/-! Every copy path in the open-list handler reads the suspended
items and fills the actual owner's open list. -/

namespace RustM4.ParserRoom.Uses.Open

open Aeneas.Std katlang_kernel RustM3 parser declarations Access.Root

abbrev Into (a : raw.Tree) (s : parser.Stack) (src dest : raw.Bundle)
    (m : Result ParserRoom.Safe.Components) :=
  Returns (fun out => ∀ xs, Safe ⟨a,xs,[]⟩ → Space.bundle ⟨a,xs,[]⟩ src →
    Space.bundle ⟨a,xs,[]⟩ dest →
    Progress ⟨a,xs,[]⟩ ⟨(ParserRoom.Safe.assembled out).tree,xs,[]⟩ ∧
      (ParserRoom.Safe.assembled out).stack = s) m

def Copies (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → parser.Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result ParserRoom.Safe.Components) :=
  ∀ b dest i r t v c s o, Into t s b dest (f i r t v c s o b dest)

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
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop2.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop4.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop6.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop9.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop11.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest (loop i r t v c s o))
    · frame_admissible
    intro loop ih i r t v c s o out run xs ok src target
    dsimp only at run
    obtain ⟨item,read,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact ⟨ok.same,rfl⟩
    obtain ⟨⟨_,u⟩,normalize,run⟩ := returned run
    obtain ⟨a,push,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    obtain ⟨mid,stack,n⟩ := normalize_open normalize ok (Space.item src read)
    have write := mid.safe.add push (mid.bundle target).1 n
    have progress := mid.trans write
    obtain ⟨last,same⟩ := ih j u.input a u.numbers u.declarations u.stack u.result out run
      xs write.safe (progress.bundle src) (progress.bundle target)
    exact ⟨progress.trans last,same.trans stack⟩

end RustM4.ParserRoom.Uses.Open
