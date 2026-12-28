import Relations.M4.Architecture

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {d : Diagram} {p r t : Part} {n m : Nat}

theorem Below.raise (h : Below d p n) (le : n ≤ m) : Below d p m := by
  induction h generalizing m with
  | node afford fee _ ih =>
    exact .node (afford.trans le) (fun e mem => (fee e mem).trans le)
      (fun e mem => ih e mem (Nat.sub_le_sub_right le _))

theorem Below.drop (h : Below d p n) {e : Arc} (mem : e ∈ d.edges p) :
    d.weight p + d.extra p e.part ≤ n ∧ Below d e.part (n - (d.weight p + d.extra p e.part)) := by
  cases h with
  | node _ f next => exact ⟨f _ mem,next _ mem⟩

theorem Descends.trans (h : Descends d p r) (more : Descends d r t) : Descends d p t := by
  induction h with
  | edge e => exact .through e more
  | through e _ ih => exact .through e (ih more)

theorem Below.no_cycle (h : Below d p n) : ¬Descends d p p := by
  induction h with
  | @node p m _ _ _ ih =>
    intro cycle
    cases cycle with
    | @edge _ e mem => exact ih e mem (.edge mem)
    | @through _ _ e mem rest => exact ih e mem (rest.trans (.edge mem))

theorem ExactHeight.unique (x : ExactHeight d p n) (y : ExactHeight d p m) : n = m :=
  Nat.le_antisymm (x.least _ y.fits) (y.least _ x.fits)

theorem ExactHeight.iff_le (x : ExactHeight d p n) : Below d p m ↔ n ≤ m :=
  ⟨x.least m,x.fits.raise⟩

end RustM4.Structural
