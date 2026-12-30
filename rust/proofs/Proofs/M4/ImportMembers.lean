import Proofs.M4.ImportArms
import Proofs.M4.ImportProjection

/-! The declaration pass only mutates bodies on the new side of the
boundary. This holds also for the imported holder of a deconstruction,
which can have an assignment tag without a changed parameter list. -/

namespace RustM4.SourceImage.Imported.Stored

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h : graph.Graph} {i : Nat} {x : graph.Algorithm}
  {owner : graph.Instance} {r : lower.Region} {text : Slice U16} {tree : raw.Tree}

private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (old : Stored i x g) (prior : i < r.bodies.val) (past : i < owner.val)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) : Stored i x h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact old
  | cons d ds ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    cases d with
    | Property =>
      obtain ⟨⟨_,n⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      exact ih more ((old.names n).declared store past) call
    | Assignment serial row id b =>
      obtain ⟨⟨_,n⟩,_,call⟩ := returned call
      obtain ⟨_,body,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have hold := (old.names n).revised edit {a with assignment := some (.Holder row)}
        (prior.trans_le (offset body))
      exact ih more ((hold.declared store past).assignment past enter) call
    | Clauses id =>
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,start,call⟩ := returned call
        exact ih more (old.family prior past start) call

theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (old : Stored i x g) (prior : i < r.bodies.val)
    (call : declareAt r text tree it g = .ok h) : Stored i x h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact old
  | cons a ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,body,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    have past := prior.trans_le (offset (r := r) body)
    rw [List.length_cons] at bound
    exact ih (it := j) tail (by omega) (members (rest_start _) old prior past step) call

end RustM4.SourceImage.Imported.Stored
