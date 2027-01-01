import Proofs.M4.SourceSheetSignatureCostFlag

/-! Ordering can append a leading callee only at a dot. The worksheet
has none. Every read in the root occurrence list is a direct call, so
retallying its ordered nodes counts no formal. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open katlang_kernel.«structure» katlang_kernel.«structure».inputs
open SourceSheetAnswers
open Configured.SourceAnswering (level_iff)

variable {o : Opening} {s : scope.Scopes} {f : Facts} {g : graph.Graph} {n : graph.Node}

private theorem direct (a : Settled o) (ans : AnswersAt a f) {l}
    (get : o.s.scopes.levels.val[(0#usize : Usize).val]? = some l)
    (mem : n ∈ l.occurrences.val) {k} (read : Reads o.l.program n k) :
    ∃ m, Points f n (.Direct m) := by
  obtain ⟨_,d,_,_,h,place⟩ := readAt get mem read
  rcases place with ⟨_,_,rfl,x,seen,r,term⟩|⟨bad,_⟩
  · obtain ⟨i,low,at_⟩ := List.mem_iff_getElem.mp seen
    have room := o.l.program.nodes.property
    obtain ⟨j,same⟩ : ∃ j : Usize, j.val = i :=
      ⟨Usize.ofNatCore i (by simp [Usize.max,Usize.numBits] at room ⊢; omega),rfl⟩
    exact ⟨_,ans.direct d h j x n r (by rw [same,List.getElem?_eq_getElem low,at_])
      term read⟩
  exact ((way o).inner d h).2.2.2.2.1 bad.symm |>.elim

private theorem leading {k} (tame : Tame g k n) (f : Facts) (s : scope.Scopes) :
    order.Facts.leading f g s n false = .ok none := by
  cases tame with
  | leaf read form =>
    rw [order.Facts.leading,(Admit.expr_iff ..).mpr read,bind_ok]
    generalize h : graph.Expression.term _ = e at form ⊢
    cases form <;> rfl
  | call read form _ _ _ | spread read form _ =>
    rw [order.Facts.leading,(Admit.expr_iff ..).mpr read,bind_ok,form]

private theorem arranged {k xs} (all : ∀ n ∈ xs, Tame g k n) {it ys v w}
    (rest : Rest it ys) (small : ys ⊆ xs) (prior : v.val ⊆ xs)
    (run : order.Facts.arranged_loop it f g s false v = .ok w) : w.val ⊆ xs := by
  induction ys generalizing it v with
  | nil =>
    rw [order.Facts.arranged_loop,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact prior
  | cons n ys ih =>
    obtain ⟨next,go,tail⟩ := RustM2.more rest
    have mem : n ∈ xs := small List.mem_cons_self
    have few : ys ⊆ xs := fun _ h => small (List.mem_cons_of_mem _ h)
    have add : ∀ u, alloc.vec.Vec.push v n = .ok u → u.val ⊆ xs := by
      intro u put j hit
      rw [Configured.SourceSealing.push_ran put] at hit
      rcases List.mem_append.mp hit with left|right
      · exact prior left
      cases List.mem_singleton.mp right
      exact mem
    rw [order.Facts.arranged_loop,go,bind_ok] at run
    obtain ⟨e,read,run⟩ := returned run
    have noneAt := leading (all n mem) f s
    simp only [noneAt,bind_ok] at run
    split at run
    all_goals first
      | (obtain ⟨_,put,run⟩ := returned run; exact ih tail few (add _ put) run)
      | (obtain ⟨o,_,run⟩ := returned run
         cases o with
         | none =>
           obtain ⟨_,put,run⟩ := returned run
           exact ih tail few (add _ put) run
         | some _ =>
           obtain ⟨_,_,run⟩ := returned run
           split at run
           · exact ih tail few prior run
           obtain ⟨_,put,run⟩ := returned run
           exact ih tail few (add _ put) run)

private theorem counted (all : ∀ k, Reads g n k → ∃ m, Points f n (.Direct m))
    {x} (run : inputs.Facts.counted f g s 0#usize n = .ok x) : x = none := by
  unfold inputs.Facts.counted at run
  obtain ⟨e,get,run⟩ := returned run
  split at run
  all_goals first
    | exact (Result.ok_injective run).symm
    | rename_i k term
      obtain ⟨_,r,hit,role⟩ := all k ⟨e,(Admit.expr_iff ..).mp get,term⟩
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => exact (Result.ok_injective run).symm
      | some v =>
        split at run
        · exact (Result.ok_injective run).symm
        simp [Facts.reference,fetch,hit,role] at run
        exact run.symm

private theorem tallyLoop {it xs v w} (rest : Rest it xs)
    (all : ∀ n ∈ xs, ∀ k, Reads g n k → ∃ m, Points f n (.Direct m))
    (run : inputs.Facts.tally_loop it f g s 0#usize v = .ok w) : w = v := by
  induction xs generalizing it with
  | nil =>
    rw [inputs.Facts.tally_loop,exhausted rest,bind_ok] at run
    exact (Result.ok_injective run).symm
  | cons n xs ih =>
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    rw [inputs.Facts.tally_loop,get,bind_ok] at run
    obtain ⟨o,call,run⟩ := returned run
    have nothing := counted (all n List.mem_cons_self) call
    subst o
    exact ih tail (fun i hit => all i (List.mem_cons_of_mem _ hit)) run

private theorem reorder {v w} (orig : v.original = alloc.vec.Vec.new _)
    (run : Votes.reorder v = .ok w) : w = v := by
  have zero : alloc.vec.Vec.len v.original = 0#usize := by rw [orig]; rfl
  rw [Votes.reorder,zero,Votes.reorder_loop0] at run
  simp at run
  rw [Votes.reorder_loop1] at run
  simp [fetch,orig] at run
  rw [←run]
  rw [←orig]

theorem noInputs {a : Settled o} {q : Swept o} {before ls v w chosen}
    (ans : AnswersAt a f)
    (list : order.Facts.arranged before o.l.program q.s 0#usize false = .ok ls)
    (vote : inputs.Facts.tally f o.l.program q.s 0#usize (alloc.vec.Vec.deref ls) = .ok v)
    (sorted : w = v ∨ Votes.reorder v = .ok w) (take : Votes.chosen w = .ok chosen) :
    chosen.val = [] := by
  rw [order.Facts.arranged] at list
  obtain ⟨l,get,list⟩ := returned list
  obtain ⟨_,iter,list⟩ := returned list
  cases Result.ok_injective iter
  have active := level_iff.mp get
  have here : o.s.scopes.levels.val[(0#usize : Usize).val]? = some l := by
    have eq : q.s.levels = o.s.scopes.levels := by rw [(swept q).1.shape]
    rwa [eq] at active
  have each := o.order.2.nodes l (List.mem_of_getElem? here)
  have rest : Rest ⟨alloc.vec.Vec.deref l.occurrences,0⟩ l.occurrences.val :=
    by simpa using rest_start (alloc.vec.Vec.deref l.occurrences)
  have seen := arranged each rest (List.Subset.refl _) (by simp) list
  unfold inputs.Facts.tally at vote
  obtain ⟨start,new,vote⟩ := returned vote
  obtain ⟨_,iter,vote⟩ := returned vote
  cases Result.ok_injective iter
  have same := tallyLoop (rest_start (alloc.vec.Vec.deref ls)) (fun i hit k read =>
    direct a ans here (seen (by simpa using hit)) read) vote
  subst v
  rw [Votes.new] at new
  obtain ⟨_,_,new⟩ := returned new
  cases Result.ok_injective new
  have fixed := sorted.elim id (reorder rfl)
  subst w
  have low := Configured.SourceReachedSettlement.Still.counted_chosen take
  simpa using low

end RustM4.Sheet.SourceSheetSignatureCost
