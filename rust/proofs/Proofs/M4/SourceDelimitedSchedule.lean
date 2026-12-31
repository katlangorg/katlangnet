import Proofs.M4.SourceDelimitedStart
import Proofs.M4.SourceOpenStart

/-! Entering a group, block or call suspends the operands below
a fresh scope. Its empty table contributes no pending declarations.
The scope itself covers the new body. Old paths stay in place. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery SourceFormJobs

private theorem next_scope {ts : Registry.Directory} {xs : List Action}
    {t : declarations.Table} {k : declarations.ScopeState}
    {how : expression.Delimited} {i : raw.Body} {start : layout.Index}
    (empty : t.order.val = []) (ix : k.table.val = ts.length) :
    families (ts ++ [t]) (.Body (.Scope k) :: .Expr (.Body how i start) :: xs) =
      families ts xs := by
  have keep : (fun n : Nat => ((ts ++ [t])[n]?.map (·.order.val)).getD []) =
      (fun n : Nat => (ts[n]?.map (·.order.val)).getD []) := by
    funext n
    by_cases h : n < ts.length
    · rw [List.getElem?_append_left h]
    rw [List.getElem?_eq_none_iff.mpr (by omega : ts.length ≤ n),
      List.getElem?_append_right (by omega)]
    cases n - ts.length <;> simp [empty]
  rw [families,keep]
  simp [families,Registry.levels,Registry.key,ix]

private theorem entered {a b : raw.Tree} {js : List Job} {i : raw.Body} {v : raw.Scope}
    (ok : Configured.Absent.Indices a) (covers : Covers a js)
    (shape : b = {a with bundles := b.bundles,bodies := b.bodies})
    (lists : a.bundles.val <+: b.bundles.val)
    (ix : i.val = a.bodies.val.length) (added : b.bodies.val = a.bodies.val ++ [v]) :
    Covers b (.body i :: js) := by
  let t := {a with bundles := b.bundles}
  have before : Covers t js := covers.extend ok rfl lists (List.prefix_refl _)
  have change : b = {t with bodies := b.bodies} := shape
  intro k s get full
  by_cases eq : k = i
  · subst k
    exact ⟨_,List.mem_cons_self,.here⟩
  have bound := (List.getElem?_eq_some_iff.mp get).choose
  rw [added,List.length_append,List.length_singleton] at bound
  have low : k.val < a.bodies.val.length := by
    have := mt UScalar.eq_of_val_eq eq
    omega
  rw [added,List.getElem?_append_left low] at get
  obtain ⟨j,mem,path⟩ := before k s get full
  refine ⟨j,List.mem_cons_of_mem _ mem,path.transport ?_ ?_⟩
  · intro n e read
    rw [change]
    refine ⟨e,read,?_⟩
    cases e.form with
    | Dot _ _ opts _ => cases opts <;> exact List.Subset.refl _
    | _ => exact List.Subset.refl _
  intro n u read
  have old : a.bodies.val[n.val]? = some u := read
  refine ⟨u,by rwa [added,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose],
    ?_,fun d h => ⟨h,?_⟩⟩
  · rw [change]
    exact List.Subset.refl _
  rw [change]
  cases d <;> exact List.Subset.refl _

theorem delimited_schedule {p q : Parser} {how : expression.Delimited} {xs : List Action}
    (tail : Machine.Pending p.stack xs)
    (ok : Configured.Absent.Indices p.tree)
    (stable : ∀ b : raw.Tree, p.tree.bundles.val <+: b.bundles.val →
      b.links = p.tree.links → saved b xs = saved p.tree xs)
    (prior : Frontier p.tree (delimited p.tree how ++ parked p xs))
    (clean : Journal.Clean (Journal.stamp q.input) →
      Covers p.tree (delimited p.tree how ++ parked p xs) ∧ needs xs = true ∧ Routed xs)
    (call : expression.Parser.delimited p how = .ok q) (live : q.input.stopped = false) :
    Active q := by
  obtain ⟨_,shape,lists,i,v,t,place,ix,added,tables,empty,front,stack⟩ :=
    source_delimited_start tail prior ok call live
  let k : declarations.ScopeState :=
    ⟨i,alloc.vec.Vec.len p.declarations.tables,place,false,false⟩
  let work := Action.Body (.Scope k) :: .Expr (.Body how i p.input.at) :: xs
  have same : SourceDeclaredJobs.destinations q.tree = SourceDeclaredJobs.destinations p.tree := by
    funext d
    rw [shape]
    cases d <;> rfl
  have heldEq : delimited q.tree how = delimited p.tree how := by cases how <;> rfl
  have before : jobs q work = .body i :: (delimited p.tree how ++ parked p xs) := by
    have old := stable q.tree lists (by rw [shape])
    have table : k.table.val = p.declarations.tables.val.length := rfl
    have groups : families q.declarations.tables.val work =
        families p.declarations.tables.val xs := by
      rw [tables]
      exact next_scope empty table
    have savedEq : saved q.tree work = .body i :: (delimited p.tree how ++ saved p.tree xs) := by
      rw [←old,←heldEq]
      simp [work,saved,held,List.append_assoc]
    have skip : needs work = false := rfl
    rw [jobs,skip,parked,groups,savedEq,parked,waiting,waiting,declared,declared,same]
    simp [List.append_assoc]
  refine ⟨work,stack,?_⟩
  unfold Roots
  rw [before]
  refine ⟨front,fun h => ?_⟩
  obtain ⟨cover,on,route⟩ := clean h
  exact ⟨entered ok cover shape lists ix added,(fun e => by cases e),fun _ => on,route⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
