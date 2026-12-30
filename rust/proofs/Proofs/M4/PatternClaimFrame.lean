import Proofs.M4.PatternClaimFee

/-! Pair the existing slot bounds with the new accounting fact.
The original parser lemmas project the bounds. The accounting
projection also follows intermediate stacks through a bind. -/

namespace RustM4.ParserRoom.PatternSlots.Claims

open Aeneas.Std katlang_kernel RustM3 parser

structure Update (a b : raw.Tree) (key : Key) : Prop extends Keeps a b where
  payment : Free a b key

structure Stage (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) (key : Key) :
    Prop extends Flow a s b u where
  payment : Move a s b u key

abbrev Fixed (a b : raw.Tree) := Update a b none
abbrev Funded (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) := Stage a s b u none

variable {a b k : raw.Tree} {s u v : Stack} {x : Action} {key : Key}

theorem Update.same (ps : b.patterns = a.patterns) (gs : b.groups = a.groups) : Fixed a b :=
  ⟨.same ps gs,.same ps gs⟩

theorem Update.refl (a) : Fixed a a := .same rfl rfl

theorem Update.trans (one : Fixed a b) (two : Update b k key) : Update a k key :=
  ⟨one.toKeeps.trans two.toKeeps,one.payment.trans two.payment⟩

theorem Update.flow (h : Update a b key) (s : Stack) : Stage a s b s key :=
  ⟨h.toKeeps.flow _,h.payment.flow _⟩

theorem Stage.refl (a s) : Funded a s a s := ⟨.refl _ _,.refl _ _⟩

theorem Stage.trans (one : Stage a s b u key) (two : Funded b u k v) : Stage a s k v key :=
  ⟨one.toFlow.trans two.toFlow,one.payment.trans two.payment⟩

theorem Stage.thenUse (one : Funded a s b u) (two : Stage b u k v key) : Stage a s k v key :=
  ⟨one.toFlow.trans two.toFlow,one.payment.thenUse two.payment⟩

theorem Stage.push (call : Stack.push s x = .ok u)
    (ready : Saved a.patterns.val.length x) : Stage a s a u (held x) :=
  ⟨⟨.refl _,fun ok => ok.push call ready⟩,Claims.push _ call⟩

end RustM4.ParserRoom.PatternSlots.Claims
