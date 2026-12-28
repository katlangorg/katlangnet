import Relations.M4.Collation

namespace RustM4.Access

open katlang_kernel

/-- All ties keep the earlier declaration. Each run combines two
consecutive slices of the preceding list. The last slice may be short. -/
inductive Blocks (g : graph.Graph) (w : Nat) : List Requirement → List Requirement → Prop where
  | empty : Blocks g w [] []
  | next {xs ys zs tail out} : xs.length = min w (xs ++ ys ++ tail).length →
      ys.length = min w (ys ++ tail).length → Interleave g xs ys zs →
      Blocks g w tail out → Blocks g w (xs ++ ys ++ tail) (zs ++ out)

inductive Ordered (g : graph.Graph) : Nat → List Requirement → List Requirement → Prop where
  | done {w xs} : List.length xs ≤ w → Ordered g w xs xs
  | step {w xs ys zs} : w < List.length xs → Blocks g w xs ys →
      Ordered g (w+w) ys zs → Ordered g w xs zs

end RustM4.Access
