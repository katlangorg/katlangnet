import Proofs.M4.JournalFrame

/-! Count lowering allocations while the parser is running.
Charge a pending open list for the greatest number of dot nodes
that normalization may still append for each item. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Lowering

def cells (a : raw.Tree) :=
  TablesUsed a + 13 * (a.patterns.val.map fun v => v.val.length).sum +
    4 * a.bodies.val.length

theorem covers {t cap profile d} (read : parser.parse t cap profile = .ok d) :
    allocationCount d ≤ cells d.tree := Blocks.allocation read

def width (a : raw.Tree) (i : Nat) :=
  match a.bundles.val[i]? with
  | none => 0
  | some items => items.val.length

def reserve (a : raw.Tree) (keys : List Nat) := (keys.map (width a)).sum

/-- Include the second structural position of each row and pattern
list and the extra space for declarations and arms. The root and
its two bundles account for the first five units separately. -/
def footprint (a : raw.Tree) :=
  cells a + (3 * a.bodies.val.length + a.bundles.val.length + a.patterns.val.length - 5)

def load (a : raw.Tree) (keys : List Nat) := footprint a + 256 * reserve a keys

/-- A direct receiver is one level down. Removing a Grace wrapper
during open normalization must also preserve the depth bound. -/
def Edge (a : raw.Tree) (f : raw.Form) (depth : Nat) :=
  match f with
  | .Dot m .. => depth ≤ 256 ∧ ∃ e, a.nodes.val[m.val]? = some e ∧ e.chain.val < depth
  | .Grace m _ => ∃ e, a.nodes.val[m.val]? = some e ∧ e.chain.val ≤ depth
  | _ => True

def Ranked (a : raw.Tree) :=
  ∀ e ∈ a.nodes.val, Edge a e.form e.chain.val

def Protected (a : raw.Tree) (keys : List Nat) :=
  keys.Nodup ∧ (∀ i ∈ keys, i < a.bundles.val.length) ∧
    ∀ scope ∈ a.bodies.val, scope.opens.val < a.bundles.val.length ∧ scope.opens.val ∉ keys

structure Valid (a : raw.Tree) (keys : List Nat) : Prop where
  ranked : Ranked a
  guarded : Protected a keys

variable {keys rest last : List Nat}

def Pays (a : raw.Tree) (keys : List Nat) (b : raw.Tree) (rest : List Nat) (fee : Nat) :=
  Valid a keys → Valid b rest ∧ load b rest ≤ load a keys + fee

def Spent (a b : raw.Tree) (fee : Nat) := ∀ keys, Pays a keys b keys fee

theorem Pays.refl (a keys) : Pays a keys a keys 0 := fun h => ⟨h,le_rfl⟩

theorem Pays.trans (ab : Pays a keys b rest i) (bc : Pays b rest c last j) :
    Pays a keys c last (i+j) := by
  intro valid
  obtain ⟨mid,one⟩ := ab valid
  obtain ⟨post,two⟩ := bc mid
  exact ⟨post,by omega⟩

theorem Pays.raise (ab : Pays a keys b rest i) (bound : i ≤ j) :
    Pays a keys b rest j :=
  fun ok => ⟨(ab ok).1,(ab ok).2.trans (Nat.add_le_add_left bound _)⟩

theorem Spent.refl (a) : Spent a a 0 := fun _ => .refl _ _

theorem Spent.trans (ab : Spent a b i) (bc : Spent b c j) : Spent a c (i+j) :=
  fun _ => (ab _).trans (bc _)

theorem Spent.raise (ab : Spent a b i) (bound : i ≤ j) : Spent a b j :=
  fun _ => (ab _).raise bound

theorem Valid.tail (ok : Valid a (i :: keys)) : Valid a keys := by
  obtain ⟨ranked,nd,fit,no⟩ := ok
  exact ⟨ranked,(List.nodup_cons.mp nd).2,fun j h => fit j (.tail _ h),
    fun s h => ⟨(no s h).1,fun mem => (no s h).2 (.tail _ mem)⟩⟩

theorem charge (a : raw.Tree) (i keys) :
    load a (i :: keys) = load a keys + 256 * width a i := by
  simp only [load,reserve,List.map_cons,List.sum_cons]
  omega

end RustM4.ParserRoom.Meter
