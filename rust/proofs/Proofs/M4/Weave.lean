import Relations.M4.Weave

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

variable {g : graph.Graph} {refs : References} {m : Inputs} {xs : List Read}
variable {s z : signature.System} {n : graph.Node} {term : graph.Term} {mode : Role}

theorem Updated.safe (u : Updated g refs m s n term mode z) (start : Safe g s)
    (ready : Present g refs n) (small : ∀ k, mode = .Guarded k → k.val < Usize.max) :
    Safe g z := by
  obtain ⟨x,read,write⟩ := u.use
  have stable : z.signatures = s.signatures := by
    have h := congrArg signature.System.signatures u.stable
    exact h
  refine ⟨by simpa [write] using start.1,by simpa [stable] using start.2.1,?_⟩
  intro i hi
  obtain ⟨y,prev,ok,bound⟩ := start.2.2 i hi
  by_cases same : i.val = n.val
  · have eq : i = n := UScalar.eq_of_val_eq same
    subst i
    have size := ready.node.trans_le start.1
    have identical : x = y := Option.some.inj (read.symm.trans prev)
    subst y
    refine ⟨placed g refs m n term mode x,by simp [write,size],?_,small⟩
    rw [stable]
    simp only [placed]
    split
    · exact fun a h => (ready.body a h).trans_le start.2.1
    · exact ok
  exact ⟨y,by simp [write,Ne.symm same,prev],
    by simpa [stable] using ok,bound⟩

theorem Weave.stable (h : Weave g refs m s xs z) : z = {s with uses := z.uses} := by
  induction h with
  | nil => rfl
  | @step n mode xs s t z e _ _ change _ ih =>
    exact ih.trans (congrArg (fun w : signature.System => {w with uses := z.uses}) change.stable)

theorem Weave.preserves (h : Weave g refs m s xs z) (start : Safe g s) (small : Small xs) :
    Safe g z := by
  induction h with
  | nil => exact start
  | @step i _ _ _ _ _ _ ready _ edit _ ih =>
    apply ih (edit.safe start ready fun k eq => small i k (by simp [eq]))
    exact fun i k mem => small i k (List.mem_cons_of_mem _ mem)

theorem Weave.readable (h : Weave g refs m s xs z) (start : Safe g s) (small : Small xs) :
    ∀ n ∈ xs.map Prod.fst, Equations.Keyed z n := by
  have post := h.preserves start small
  suffices atNode : ∀ n ∈ xs.map Prod.fst, n.val < g.nodes.val.length from
    fun i hi => post.2.2 i (atNode i hi)
  clear start small post
  induction h with
  | nil => simp
  | step ready _ _ _ ih =>
    rw [List.map_cons,List.forall_mem_cons]
    exact ⟨ready.node,ih⟩

theorem Weave.append {t : signature.System} {ys : List Read} (a : Weave g refs m s xs t)
    (b : Weave g refs m t ys z) : Weave g refs m s (xs ++ ys) z := by
  induction a with
  | nil => exact b
  | step p q r _ ih => exact .step p q r (ih b)

end RustM4.Roles
