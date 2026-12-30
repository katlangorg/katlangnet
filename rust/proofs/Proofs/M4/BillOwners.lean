import Proofs.M4.BillProjection
import Proofs.M4.BillFamily

/-! Accumulate the charges in actual declaration order. The owner
of a declaration has already been allocated. New wrappers and group
bodies pay from fresh slots, so only raw destinations remain. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel RustM2 Lowering ParserRoom

variable {g h : graph.Graph} {r : lower.Region} {text : Slice U16}
  {owner : graph.Instance} {tree : raw.Tree}

private theorem declare_members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h)
    (zero : r.bodies.val = 0) :
    Claims g h (ds.flatMap (Bundles.destinations tree)) := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact (Step.refl _).adjust fun _ => by simp [free,cost]
  | cons d ds ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call

    rw [List.flatMap_cons]
    cases d with
    | Property word b pub marker =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨id,entry,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      have step := (Step.names g names).trans (Step.declared store)
      refine Step.chain ?_ (ih more call)
      apply step.adjust
      intro k
      change free k + use id.val k ≤ cost [b.val] k ∧ _ ≤ cost [b.val] k ∧ _
      rw [body zero entry]
      simp [free,use,cost]
    | Assignment serial row id b =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨holder,entry,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have hold := Step.keep edit {a with assignment := some (.Holder row)} rfl rfl rfl
      have start := (Step.names g names).before hold
      have first := start.before (Step.declared store)
      have step := first.after (Step.assignment enter)
      refine Step.chain ?_ (ih more call)
      apply step.adjust
      intro k
      change use holder.val k ≤ cost [b.val] k ∧ _ ≤ cost [b.val] k ∧ _
      rw [body zero entry]
      simp [free,use,cost]
    | Clauses id =>
      obtain ⟨o,read,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,start,call⟩ := returned call
        have selected : tree.groups.val[id.val]? = some cs := by
          simpa only [fetch,deref_val,Result.ok.injEq] using read
        have step := Step.family start zero
        refine Step.chain ?_ (ih more call)
        simpa [Bundles.destinations,Registry.posted,Registry.bodies,selected,Blocks.prop,
          Shells.cell] using step

theorem Step.owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h)
    (zero : r.bodies.val = 0) : Claims g h (ss.flatMap (Bundles.addresses tree)) := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact (Step.refl _).adjust fun _ => by simp [free,cost]
  | cons a ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound

    rw [List.flatMap_cons]
    have placed := declare_members (rest_start _) step zero
    rw [deref_val] at placed
    exact placed.chain (ih (it := j) tail (by omega) call)

end RustM4.Configured.Absent.Bill
