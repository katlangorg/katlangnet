import Proofs.M4.NoticeCalls

/-! Equivalence of one counter update with the omitted error writes
after the report prefix is full. This includes saturation of either
counter. The ordinal on each hidden diagnostic is retained. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

def notice (site : Option graph.Site) (j i : Usize) : Event :=
  ⟨.Rewrite,site,.Forward j i,.Error⟩

def bump (s : Bag) (n : Usize) : Bag :=
  {s with
    errors := core.num.Usize.saturating_add s.errors n
    count := core.num.Usize.saturating_add s.count n
    dropped := some .Error}

def finish (s : Bag) (n : Usize) : Bag :=
  if n > 0#usize then bump s n else s

private theorem combine (x y z : Usize) (next : y.val + 1 = z.val) :
    core.num.Usize.saturating_add (core.num.Usize.saturating_add x 1#usize) y =
      core.num.Usize.saturating_add x z := by
  apply UScalar.eq_of_val_eq
  simp only [Structural.saturated]
  have one : (1#usize).val = 1 := rfl
  omega

private theorem before (s : Bag) (n : Usize) (pos : 0 < n.val) :
    finish (bump s 1#usize) (core.num.Usize.saturating_sub n 1#usize) = bump s n := by
  let k := core.num.Usize.saturating_sub n 1#usize
  have next : k.val + 1 = n.val := by simp [k,RustM3.sub_val]; omega
  by_cases left : k > 0#usize
  · change finish _ k = _
    rw [finish,ite_eq_left left]
    simp only [bump,combine _ k n next]
  have eq : n = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.lt_equiv] at left ⊢
    omega
  change finish _ k = _
  rw [finish,ite_eq_right left,eq]

theorem compressed (s : Bag) (site : Option graph.Site) (j n : Usize) (xs : List Usize)
    (full : ¬alloc.vec.Vec.len s.prefix < s.available) (size : xs.length = n.val) :
    Writes s (finish s n) (xs.map (notice site j)) := by
  induction xs generalizing s n with
  | nil =>
    have zero : ¬ n > 0#usize := by simp [UScalar.lt_equiv,← size]
    rw [finish,ite_eq_right zero]
    exact .keep rfl
  | cons i xs ih =>
    rw [List.length_cons] at size
    have pos : 0 < n.val := by omega
    have step : Writes s (bump s 1#usize) [notice site j i] := by
      apply Writes.add
      simp only [reports.Reports.record,notice,full,lift,bump,bind_ok,
        ite_true,ite_false,ite_self]
    have tail := ih (bump s 1#usize) (core.num.Usize.saturating_sub n 1#usize) full
      (by simp [RustM3.sub_val,← size])
    rw [before s n pos] at tail
    have test : n > 0#usize := by simpa [UScalar.lt_equiv] using pos
    rw [finish,ite_eq_left test]
    exact step.thenDo tail

end RustM4.Reporting.Forward
