import Proofs.M4.ForestProjection
import Proofs.M4.ForestFamily

/-! Any group selected from the document refers only to the
source header pool. Assignment helpers use their own fresh
signatures and preserve all of those source addresses. -/

namespace RustM4.Configured.Absent.Forest

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h : graph.Graph} {r : lower.Region} {text : Slice U16}
  {owner : graph.Instance} {tree : raw.Tree}

def Pool (r : lower.Region) (tree : raw.Tree) (g : graph.Graph) :=
  ∀ cs ∈ tree.groups.val, ∀ c ∈ cs.branches.val, Clause r g c

theorem Pool.later (pool : Pool r tree g) (safe : Safe g) (step : Step g h) :
    Pool r tree h := fun cs seen c arm => (pool cs seen c arm).later safe step

private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h)
    (safe : Safe g) (pool : Pool r tree g) : Step g h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons d ds ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call

    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      have step := (Step.names g names).trans (Step.declared store)
      exact step.trans (ih more call (step.keeps safe) (pool.later safe step))
    | Assignment serial row id b =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have hold := Step.revise edit {a with assignment := some (.Holder row)}
        fun old => ⟨old.head,old.arms⟩
      have start := (Step.names g names).trans hold
      have first := start.trans (Step.declared store)
      have step := first.trans (Step.assignment enter)
      exact step.trans (ih more call (step.keeps safe) (pool.later safe step))
    | Clauses id =>
      obtain ⟨o,read,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,start,call⟩ := returned call
        have selected : tree.groups.val[id.val]? = some cs := by
          simpa only [fetch,deref_val,Result.ok.injEq] using read
        have step := Step.family start safe (pool cs (List.mem_of_getElem? selected))
        exact step.trans (ih more call (step.keeps safe) (pool.later safe step))

theorem Step.owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h)
    (safe : Safe g) (pool : Pool r tree g) : Step g h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons a ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound

    have placed := members (rest_start _) step safe pool
    apply placed.trans
    exact ih (it := j) tail (by omega) call (placed.keeps safe)
      (pool.later safe placed)

end RustM4.Configured.Absent.Forest
