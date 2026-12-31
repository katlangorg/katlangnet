import Proofs.M4.SourceParserRoots
import Proofs.M4.SourceRawCarriers

/-! A callback may reuse the block in its one row. Otherwise the
new body has no declarations and its output still leads to every
old row. Appending an empty list leaves even a missing list's
sequence of jobs unchanged. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel SourceFormJobs parser
open SourceImage.Discovery (Job)

variable {a b : raw.Tree} {xs : List Job} {i : raw.Body} {out : raw.Bundle}

theorem saved_of_rows (eq : ∀ k, rows b k = rows a k) (links : b.links = a.links)
    (ys : List Action) : saved b ys = saved a ys := by
  have args (how) : delimited b how = delimited a how := by
    cases how <;> rfl
  have cmp (n c) : comparison b n c = comparison a n c := by
    cases c <;> simp only [comparison,uses,links]
  have same : held b = held a := by
    funext x
    cases x with
    | Expr e => cases e <;> simp only [held,eq,cmp,args]
    | Body d => cases d <;> simp only [held,eq]
    | _ => rfl
  rw [saved,same]
  rfl

theorem body_paths {braced : Bool} (run : raw.Tree.body a out braced = .ok (i,b)) :
    b.groups = a.groups ∧ (∀ ys, saved b ys = saved a ys) ∧
    (Covers a (rows a out ++ xs) → Covers b (.body i :: xs)) := by
  rw [raw.Tree.body] at run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  rw [raw.Tree.bundle] at make
  obtain ⟨v,push,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨u,put,run⟩ := returned run
  cases Result.ok_injective run
  let s : raw.Scope := ⟨alloc.vec.Vec.len a.bundles,alloc.vec.Vec.new _,out,braced⟩
  let t := {a with bundles := v,bodies := u}
  have lists : v.val = a.bundles.val ++ [alloc.vec.Vec.new _] := Host.pushedAny push
  have bodies : u.val = a.bodies.val ++ [s] := Host.pushedAny put
  have same (k : raw.Bundle) : rows t k = rows a k := by
    by_cases low : k.val < a.bundles.val.length
    · exact stored_rows (t := t) ⟨_,lists.symm⟩ low
    by_cases last : k.val = a.bundles.val.length
    · simp [rows,t,last,lists]
    simp only [rows,t,lists,List.getElem?_eq_none (show a.bundles.val.length ≤ k.val by omega),
      List.getElem?_eq_none (show (a.bundles.val ++ [alloc.vec.Vec.new _]).length ≤ k.val by
        simp; omega)]
  have forms (f) : uses t f = uses a f := by
    cases f with
    | Dot _ _ args _ => cases args <;> simp only [uses,same]
    | Comparison => rfl
    | _ => simp only [uses,same]
  refine ⟨rfl,saved_of_rows same rfl,?_⟩
  intro prior j x get full
  change u.val[j.val]? = some x at get
  rw [bodies] at get
  have low : j.val < a.bodies.val.length := by
    have length := (List.getElem?_eq_some_iff.mp get).choose
    rw [List.length_append,List.length_singleton] at length
    by_contra later
    rw [show j.val = a.bodies.val.length by omega] at get
    have eq : s = x := by simpa using get
    subst x
    exact full rfl
  rw [List.getElem?_append_left low] at get
  obtain ⟨k,mem,path⟩ := prior j x get full
  have kept : Contains t j k := by
    refine Contains.transport (a := a) (t := t) (fun _ _ h => ⟨_,h,by rw [forms]⟩) ?_ path
    intro m y read
    have ok : t.bodies.val[m.val]? = some y := by
      change u.val[m.val]? = some y
      rwa [bodies,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact ⟨_,ok,by simp only [source_rows,same]; exact List.Subset.refl _,fun _ h => ⟨h,by rfl⟩⟩
  rcases List.mem_append.mp mem with row | other
  · have here : t.bodies.val[a.bodies.val.length]? = some s := by simp [t,bodies]
    refine ⟨_,List.mem_cons_self,Contains.field here (List.mem_append_right _ ?_) kept⟩
    rwa [same]
  exact ⟨_,List.mem_cons_of_mem _ other,kept⟩

theorem output_paths {p q : Parser} (call : declarations.Parser.output_body p out = .ok (i,q)) :
    q.tree.groups = p.tree.groups ∧ (∀ ys, saved q.tree ys = saved p.tree ys) ∧
    (Covers p.tree (rows p.tree out ++ xs) → Covers q.tree (.body i :: xs)) := by
  rw [declarations.Parser.output_body] at call
  obtain ⟨o,check,call⟩ := returned call
  cases o
  case' some n =>
    obtain ⟨e,get,call⟩ := returned call
    cases form : e.form <;> rw [form] at call
    case Block =>
      cases Result.ok_injective call
      obtain ⟨_,read,equal⟩ := RustM3.Projection.single check
      refine ⟨rfl,fun _ => rfl,?_⟩
      simp only [rows,read,Option.map_some,Option.getD_some,equal,
        List.map_cons,List.map_nil,List.singleton_append]
      intro prior j y step full
      obtain ⟨k,mem,path⟩ := prior j y step full
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨_,List.mem_cons_self,(Contains.block (RustM3.Projection.node get) form).mp path⟩
      exact ⟨_,List.mem_cons_of_mem _ old,path⟩
  all_goals
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    cases Result.ok_injective call
    exact body_paths make

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
