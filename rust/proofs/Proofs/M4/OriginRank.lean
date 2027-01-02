import Proofs.M4.OriginQueries

/-! The two initialized namespaces and the actual enrollment prefix
already bound the lexical forest. Inspection can change three flags
but cannot change the path to the parent. This argument also applies
to a prefix containing pending bodies. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
  {base math : graph.Algorithm} {entry : Option graph.Instance}

theorem Initial.ordered (start : Initial s g p base math) (data : Outer g p base math) :
    s.levels.val.length = g.bodies.val.length ∧ Forest s.levels.val (rankOf p) := by
  obtain ⟨l,u,v,_,unattached,_,_,_,levels⟩ := start.levels
  have bound := (List.getElem?_eq_some_iff.mp data.bindings.1).choose
  have offset := (List.getElem?_eq_some_iff.mp data.module.1).choose
  refine ⟨by simp [levels],?_⟩
  intro i j up
  obtain ⟨b,read,parent⟩ := Option.bind_eq_some_iff.mp up
  by_cases right : p.math.val = i.val
  · have same := UScalar.eq_of_val_eq right
    subst i
    simp [levels,offset] at read
    subst b
    change some p.owner = some j at parent
    cases Option.some.inj parent
    have ne : p.math.val ≠ p.owner.val :=
      fun h => data.separate (UScalar.eq_of_val_eq h.symm)
    exact ⟨by simp [marker,levels,bound,ne],by simp [rankOf,data.separate]⟩
  by_cases left : p.owner.val = i.val
  · have same := UScalar.eq_of_val_eq left
    subst i
    simp [levels,right,bound] at read
    subst b
    cases parent
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  simp [levels] at inside
  simp [levels,left,right,inside] at read
  subst b
  rw [unattached] at parent
  contradiction

private theorem inspected_parents {xs ys} (same : List.Forall₂ (fun old now : scope.Level =>
    now = {old with
      reaches := now.reaches
      opens_module := now.opens_module
      fixed_list := now.fixed_list}) xs ys) :
    ys.map scope.Level.parent = xs.map scope.Level.parent := by
  induction same with
  | nil => rfl
  | cons eq _ ih => rw [List.map_cons,List.map_cons,ih,eq]

theorem ordered_origins (source : Completion.ScopeOrigins g p entry s) :
    s.levels.val.length = g.bodies.val.length ∧ ∃ h, Ranked s h := by
  obtain ⟨_,_,u,t,data,start,_,_,_,history,_,_,_,_,_,_,_,flags⟩ := source
  obtain ⟨size,initial⟩ := start.ordered data
  have moved : t.levels.val.length = u.levels.val.length ∧ ∃ h, Forest t.levels.val h := by
    cases entry with
    | none =>
      change t = u at history
      rw [history]
      exact ⟨rfl,_,initial⟩
    | some i =>
      obtain ⟨_,_,path⟩ := history
      exact path.traversal initial
  obtain ⟨width,h,forest⟩ := moved
  have eq := inspected_parents flags
  have after : s.levels.val.length = t.levels.val.length := by
    simpa only [List.length_map] using congrArg List.length eq
  refine ⟨after.trans (width.trans size),h,?_⟩
  constructor
  intro i l read k edge
  have old := congrArg (fun vs => vs[i.val]?) eq
  simp only [List.getElem?_map,read,Option.map_some,edge] at old
  obtain ⟨a,atLevel,up⟩ := Option.map_eq_some_iff.mp old.symm
  rw [after]
  exact (Forest.ranked (s := t) forest).link i a atLevel k up

end RustM4.Ownership
