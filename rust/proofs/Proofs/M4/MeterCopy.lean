import Proofs.M4.Weights
import Proofs.M4.MeterUp
import Proofs.M4.MeterPut

/-! The open-list loop pays for one descending chain per target.
The destination is distinct from the source and from every other
pending list, so no iteration increases a surviving reserve. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations RustM2

private theorem next {i j : Usize} (read : raw.Tree.item a out i = .ok (some n))
    (inc : lift (core.num.Usize.saturating_add i 1#usize) = .ok j) :
    i.val < width a out.val ∧ j.val = i.val + 1 := by
  cases Result.ok_injective inc
  simp only [raw.Tree.item,fetch,deref_val,bind_ok] at read
  cases h : a.bundles.val[out.val]? with
  | none => simp [h] at read
  | some items =>
    rw [h] at read
    have low : i.val < items.val.length := by
      cases item : items.val[i.val]? with
      | none => simp [item] at read
      | some => exact (List.getElem?_eq_some_iff.mp item).choose
    have room := low.trans_le items.property
    refine ⟨by simpa [width,h] using low,?_⟩
    rw [Structural.saturated]
    exact Nat.min_eq_right room

abbrev Into (a : raw.Tree) (s : parser.Stack) (src dest : raw.Bundle) (i : Usize)
    (m : Result ParserRoom.Safe.Components) :=
  Returns (fun out => ∀ keys, Valid a keys → dest.val ∉ keys → dest.val ≠ src.val →
    Pays a keys (ParserRoom.Safe.assembled out).tree keys (256 * (width a src.val - i.val)) ∧
      (ParserRoom.Safe.assembled out).stack = s) m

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
    intro loop ih i r t v c s o out run keys ok miss sep
    dsimp only at run
    obtain ⟨item,read,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact ⟨(Pays.refl t keys).raise (Nat.zero_le _),rfl⟩
    obtain ⟨⟨_,u⟩,copy,run⟩ := returned run
    obtain ⟨a,push,run⟩ := returned run
    obtain ⟨j,inc,run⟩ := returned run
    obtain ⟨low,num⟩ := next read inc
    obtain ⟨step,same,old⟩ := normalize copy ok.ranked
    change u.tree.bundles = t.bundles at old
    have first := (step keys).trans (private_put push miss)
    have width_eq : width a b.val = width t b.val := by
      simp only [width,(Blocks.put push).other _ sep,old]
    obtain ⟨last,stack⟩ := ih j u.input a u.numbers u.declarations u.stack u.result out run
      keys (first ok).1 miss sep
    exact ⟨(first.trans last).raise (by omega),stack.trans same⟩

end RustM4.ParserRoom.Meter
