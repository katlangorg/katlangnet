import Proofs.M4.AbsentProjection
import Proofs.M4.AbsentFamilies
import Proofs.M4.AbsentBudget

/-! Each declaration spends its own charge. The width used by
assignment lowering is the width in the actual raw pattern table,
including holes repaired before publication. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open ParserRoom Lowering

variable {h : graph.Graph} {r : lower.Region} {text : Slice U16}
  {owner : graph.Instance} {tree : raw.Tree}

private theorem scanned {id : raw.Patterns} {v}
    (read : raw.Tree.pattern_list tree id = .ok v) :
    Targets.width tree id.val = v.val.length := by
  simp only [raw.Tree.pattern_list,fetch,deref_val,bind_ok] at read
  cases get : tree.patterns.val[id.val]? with
  | none => simp [get] at read
  | some items =>
    simp [get] at read
    subst v
    simp [Targets.width,get]

private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) :
    Frame g h (membersCost tree ds) := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .same rfl rfl rfl rfl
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
      have step := (Frame.names g names).trans (declared store)
      exact (step.trans (ih more call)).raise (by simp [membersCost,Registry.posted,Targets.slot])
    | Assignment serial row id b =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,read,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have hold := modify_body edit {a with assignment := some (.Holder row)} rfl rfl
      have start := ((Frame.names g names).trans hold).trans (declared store)
      refine (((start.trans (assignment enter)).trans (ih more call))).raise ?_
      simp only [membersCost,Registry.posted,Targets.slot,List.flatMap_cons,List.nil_append,
        List.singleton_append,List.map_cons,List.sum_cons,scanned read]
      omega
    | Clauses =>
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,start,call⟩ := returned call
        refine ((family start).trans (ih more call)).raise ?_
        simp only [membersCost,Registry.posted,Targets.slot,List.flatMap_cons,List.nil_append,
          List.singleton_append,List.length_cons]
        omega

theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h) : Frame g h (laterCost tree ss) := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .same rfl rfl rfl rfl
  | cons a ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    rw [one_more]
    simpa only [deref_val] using (members (rest_start _) step).trans (ih (it := j) tail (by omega) call)

end RustM4.Configured.Absent
