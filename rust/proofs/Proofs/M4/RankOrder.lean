import Relations.M4.Forest
import Proofs.M4.LayoutRead

/-! No caller-supplied height or depth bound is needed. A parent has
strictly fewer ancestors than its child. Counting the indices in the
physical table also bounds paths in the presence of clause binders. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

variable {links : List Level}

private theorem strict_count {p q : Nat → Bool} {i : Nat} {xs : List Nat}
    (member : i ∈ xs) (low : p i = false) (high : q i = true)
    (includeAll : ∀ x, p x → q x) : xs.countP p < xs.countP q := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem member
  have side (ys : List Nat) : ys.countP p ≤ ys.countP q :=
    List.countP_mono_left fun j _ => includeAll j
  have left := side before
  have right := side after
  simp only [List.countP_append,List.countP_cons,low,high,Bool.false_eq_true,ite_false,ite_true]
  omega

theorem Forest.ranked (order : Forest links) (room : 4 * links.length ≤ Usize.max) :
    ∃ height, Ranked links height := by
  classical
  let above := fun (i : graph.Instance) j => decide (Ancestor links i.val j)
  let height := fun i => (List.range links.length).countP (above i)
  refine ⟨height,?_,?_⟩
  · intro i bound
    have cap : height i ≤ links.length := by
      simpa only [List.length_range] using
        (List.countP_le_length (p := above i) (l := List.range links.length))
    omega
  intro i x read p parent
  have inside := order.inside _ _ read p parent
  refine ⟨inside,?_⟩
  apply strict_count (p := above p) (q := above i) (List.mem_range.mpr inside)
  · simp [above,order.acyclic]
  · exact decide_eq_true (.immediate read parent)
  intro j hit
  exact decide_eq_true (.further read parent (of_decide_eq_true hit))

theorem ranking {g : graph.Graph} {s : scope.Scopes} {m : budget.Meter} {f : exposure.Flow}
    (created : exposure.Flow.new g s m = .ok f)
    (order : Forest (physical g s)) : ∃ height, Ranked (physical g s) height := by
  obtain ⟨_,_,eq,size⟩ := construct (layout_created created)
  apply order.ranked
  rw [←eq,size]
  exact Root.capacity created

end RustM4.Access
