import Proofs.M4.ExtentCore

/-! A consumer may write one row or link. A delimiter can
return a previously allocated node, so store its unit on the closing
callback until that callback runs. Only active stack entries count. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open Blocks (consumes produces Typed)
open expression

def SupplySlot (a : raw.Tree) : Supply → Prop
  | .SpreadReceiver _ n _ => n.val < a.nodes.val.length
  | _ => True

def DelimitedSlot (a : raw.Tree) : Delimited → Prop
  | .Arguments supply | .Trailing supply => SupplySlot a supply
  | _ => True

def Slot (a : raw.Tree) : Action → Prop
  | .Expr (.Brackets _ r _) => r.val < a.bundles.val.length
  | .Expr (.Body how _ _) => DelimitedSlot a how
  | .Body (.Assignment assn) => assn.rows.val < a.bundles.val.length
  | _ => True

def pending : Action → Nat
  | .Expr (.Body ..) | .Expr (.Brackets ..) => 1
  | _ => 0

def coin (flag : Bool) : Nat := if flag then 1 else 0

def Stored (a : raw.Tree) (xs : List Action) (free : Nat) :=
  (∀ x ∈ xs, Slot a x) ∧ ∃ k, Valid a (keys xs) k ∧ k + (xs.map pending).sum + free ≤ stock a

def Tail (a : raw.Tree) (s : parser.Stack) (expects : Bool) (free : Nat) :=
  ∃ xs, Machine.Pending s xs ∧ Typed xs expects ∧ Stored a xs free

def Active (p : Parser) :=
  ∃ xs ready, Machine.Pending p.stack xs ∧ Stored p.tree xs (coin ready) ∧
    (p.input.stopped = false → Typed xs ready)

def Start (p : Parser) (x : Action) :=
  ∃ xs, Machine.Pending p.stack xs ∧ Typed xs (produces x) ∧
    Stored p.tree (x :: xs) (coin (consumes x))

theorem Growth.supply {z} (ab : Growth a b) (h : SupplySlot a z) : SupplySlot b z := by
  cases z <;> first | exact trivial | exact Nat.lt_of_lt_of_le h ab.nodes

theorem Growth.slot (ab : Growth a b) (h : Slot a x) : Slot b x := by
  cases x with
  | Body d =>
    cases d <;> first | exact trivial | exact Nat.lt_of_lt_of_le h ab.bundles
  | Expr e =>
    cases e <;> try exact trivial
    case Brackets => exact Nat.lt_of_lt_of_le h ab.bundles
    case Body how _ _ => cases how <;> first | exact trivial | exact ab.supply h
  | _ => exact trivial

theorem Stored.less (h : Stored a xs i) (le : j ≤ i) : Stored a xs j := by
  obtain ⟨ok,k,v,room⟩ := h
  exact ⟨ok,k,v,by omega⟩

theorem Stored.change (h : Stored a xs i) (step : Change a (keys xs) b (keys xs) i j) :
    Stored b xs j := by
  obtain ⟨ok,k,v,room⟩ := h
  obtain ⟨l,w,fits⟩ := step.apply v
  exact ⟨fun z m => step.toGrowth.slot (ok z m),l,w,by omega⟩

theorem Stored.slot (h : Stored a (x :: xs) i) : Slot a x := h.1 _ (.head _)

theorem Stored.pop (h : Stored a (x :: xs) i) (empty : key x = []) :
    Stored a xs (i + pending x) := by
  obtain ⟨ok,k,v,room⟩ := h
  simp only [keys,List.flatMap_cons,empty,List.nil_append] at v
  simp only [List.map_cons,List.sum_cons] at room
  exact ⟨fun z m => ok z (.tail _ m),k,v,by omega⟩

theorem Stored.push (h : Stored a xs i) (empty : key x = []) (safe : Slot a x)
    (room : j + pending x ≤ i) : Stored a (x :: xs) j := by
  obtain ⟨ok,k,v,fits⟩ := h
  refine ⟨List.forall_mem_cons.mpr ⟨safe,ok⟩,k,?_,?_⟩
  · simpa only [keys,List.flatMap_cons,empty,List.nil_append] using v
  simp only [List.map_cons,List.sum_cons]
  omega

end RustM4.ParserRoom.Extent
