import Relations.M4.Ownership

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

private def orderAt {α : Type} (t : scope.Index α) (i : Usize) : List (List Nat) :=
  (t.keys.keys.val[i.val]?.map fun k =>
    [k.symbols.val.map UScalar.val,k.coefficients.val.map UScalar.val]).getD []

structure IndexLayout {α : Type} (t : scope.Index α) : Prop where
  bound : ∀ r ∈ t.keys.runs.val, ∀ i ∈ r.val, i.val < t.keys.keys.val.length
  sorted : ∀ r ∈ t.keys.runs.val, r.val.Pairwise (fun i j => orderAt t i ≤ orderAt t j)
  covers : ∀ i : Usize, i.val < t.keys.keys.val.length → i ∈ t.keys.runs.val.flatMap (·.val)
  count : (t.keys.runs.val.flatMap (·.val)).length = t.keys.keys.val.length
  levels : t.keys.runs.val.length ≤ t.keys.keys.val.length
  unique : t.keys.keys.val.Nodup
  size : t.keys.keys.val.length = t.entries.val.length

end RustM4.Ownership
