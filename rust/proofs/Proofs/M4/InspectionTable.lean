import Proofs.M4.Architecture
import Proofs.M4.Finish
import Relations.M4.FirstRefusal

namespace RustM4.Structural

open Aeneas.Std katlang_kernel Ownership

abbrev Walk := preflight.Walk
abbrev Trail := List Part

def reached (w : Walk) : Reached := fun p => ∃ i, At w p i

/-- Seen entries are counted once. An unfinished entry belongs to the
current path. All other entries contain the least affordable height. -/
structure Memo (d : Diagram) (w : Walk) (path : Trail) : Prop where
  ok : Consistent w
  index : Aligned w.slots
  registered : ∃ xs : List Part, xs.Nodup ∧ (∀ p ∈ xs, p ∈ d.nodes) ∧
    xs.length = w.heights.val.length ∧ ∀ p, p ∈ xs ↔ ∃ i, At w p i
  active : ∀ p ∈ path, Measured w p none
  exactAt : ∀ p v, Measured w p v →
    match v with
    | none => p ∈ path
    | some h => ExactHeight d p h.val

variable {d : Diagram} {g : graph.Graph} {q : Profile}
variable {w : Walk} {path : Trail} {p : Part} {i j : Usize}

theorem unique_slot (memo : Memo d w path) (one : At w p i) (two : At w p j) : i = j := by
  have eq := Result.ok_injective ((seen memo.index one).symm.trans (seen memo.index two))
  exact Option.some.inj eq

theorem Memo.cell (memo : Memo d w path) (slot : At w p i) (onPath : p ∈ path) :
    w.heights.val[i.val]? = some none := by
  obtain ⟨j,entry,openSlot⟩ := memo.active p onPath
  rwa [unique_slot memo slot entry]

theorem vacant (memo : Memo d w path) (mem : p ∈ d.nodes) (empty : ¬∃ i, At w p i) :
    w.heights.val.length < d.nodes.length := by
  obtain ⟨xs,distinct,inside,len,known⟩ := memo.registered
  have head : p ∉ xs := fun h => empty ((known p).mp h)
  have noRepeat := List.nodup_cons.mpr ⟨head,distinct⟩
  have sub : p::xs ⊆ d.nodes := List.cons_subset.mpr ⟨mem,fun {_} => inside _⟩
  have size := noRepeat.length_le_of_subset sub
  simpa [len] using size

theorem Memo.work (memo : Memo d w path) (pending : walk.Pending preflight.Step) :
    Memo d {w with work := pending} path :=
  ⟨⟨memo.ok.length,memo.ok.bounds,memo.ok.distinct⟩,memo.index,memo.registered,memo.active,memo.exactAt⟩

end RustM4.Structural
