import Proofs.M4.MeterCost

/-! The fee is an upper bound independent of the stack. For a list,
only a write into a pending open list can increase normalization
work. Charge this part against the keys *below* that frame, so
pushing another frame never changes an earlier reservation. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

def fee : Action → Nat
  | .Pattern task =>
    match task with
    | .Atom _ | .Close .. => 13
    | .More _ | .Meta .. => 0
  | .Expr step =>
    match step with
    | .List .. => 288
    | .More .. => 256
    | .Expression _ | .Unary | .Primary => 32
    | .Body .. => 6
    | .Binary .. | .Brackets .. | .Negate _ => 1
    | .Retired .. => 3
    | .Compare .. => 2
    | .Operators _ | .Power | .Postfix => 0
  | .Body step =>
    match step with
    | .Scope _ => 0
    | .Head _ => 302
    | .Property .. | .Clause _ | .Assignment _ => 10
    | .Target _ => 288
    | .More _ => 256
  | .Exit => 0

def key : Action → List Nat
  | .Body (.Target list) | .Body (.More list) => [list.items.val]
  | _ => []

def keys (xs : List Action) := xs.flatMap key

def putFee (out : raw.Bundle) (xs : List Action) :=
  if out.val ∈ keys xs then 256 else 0

def dueFee (x : Action) (xs : List Action) :=
  match x with
  | .Expr (.List out _) => 32 + putFee out xs
  | .Expr (.More out _) => putFee out xs
  | _ => fee x

def minimumFee : Action → Nat
  | .Expr (.List ..) => 32
  | .Expr (.More ..) => 0
  | x => fee x

theorem due_bounds (x : Action) (xs : List Action) :
    minimumFee x ≤ dueFee x xs ∧ dueFee x xs ≤ fee x := by
  cases x with
  | Expr e =>
    cases e <;> try exact ⟨le_rfl,le_rfl⟩
    all_goals
      simp only [minimumFee,dueFee,putFee,fee]
      split <;> decide
  | _ => exact ⟨le_rfl,le_rfl⟩

def reserved : List Action → Nat
  | [] => 0
  | x :: xs => dueFee x xs + reserved xs

def total (a : raw.Tree) (xs : List Action) := load a (keys xs) + reserved xs

theorem cons (a x xs) (empty : key x = []) : total a (x :: xs) = total a xs + dueFee x xs := by
  simp only [total,keys,List.flatMap_cons,empty,List.nil_append,reserved]
  omega

theorem billing (a x xs i) (one : key x = [i]) :
    total a (x :: xs) = total a xs + 256 * width a i + dueFee x xs := by
  simp only [total,keys,List.flatMap_cons,one,List.singleton_append,charge,
    reserved]
  omega

def Balance (a : raw.Tree) (xs : List Action) (b : raw.Tree) (ys : List Action) (i : Nat) :=
  Valid a (keys xs) → Valid b (keys ys) ∧ total b ys ≤ total a xs + i

variable {zs : List Action}

theorem pay (h : Pays a (keys xs) b (keys ys) i)
    (bound : reserved ys + i ≤ reserved xs + j) : Balance a xs b ys j := by
  intro valid
  obtain ⟨after,cost⟩ := h valid
  exact ⟨after,by unfold total;omega⟩

theorem Balance.trans (h : Balance a xs b ys i) (g : Balance b ys c zs j) :
    Balance a xs c zs (i+j) := by
  intro valid
  obtain ⟨mid,f⟩ := h valid
  obtain ⟨last,s⟩ := g mid
  exact ⟨last,by omega⟩

theorem Balance.raise (h : Balance a xs b ys i) (bound : i ≤ j) :
    Balance a xs b ys j :=
  fun ok => ⟨(h ok).1,(h ok).2.trans (Nat.add_le_add_left bound _)⟩

theorem Balance.same (a xs) : Balance a xs a xs 0 := fun ok => ⟨ok,le_rfl⟩

end RustM4.ParserRoom.Meter
