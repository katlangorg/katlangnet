import Proofs.M4.Settle
import Proofs.M4.RowInputs

namespace RustM4.Access

open Aeneas.Std katlang_kernel

variable {d : Network} {f : Flow} {xs : List Job}

private theorem keys {ns : List Need} (unique : ns.Nodup) : (Rows.keysOf ns).Nodup := by
  apply List.Nodup.map _ unique
  intro a b eq
  cases a
  cases b
  simp at eq
  obtain ⟨rfl,rfl⟩ := eq
  rfl

theorem valid_rows (valid : Routed d) (cur : Current d f xs) : Rows.ValidRows f := by
  intro i hit
  rw [cur.rows] at hit
  obtain ⟨q,read,_⟩ := cur.address i _ (List.getElem?_eq_getElem (valid.captured i hit))
  exact ⟨q,read,keys (cur.counts i q read).1⟩

theorem needed (cur : Current d f xs) (fixed : Fixed d f) (root : graph.Instance)
    (j : Nat) (n : graph.Name) :
    Rows.refers f root j n = true ↔ ∃ slot, d.rows[j]? = some slot ∧ Reaches d slot ⟨n,root⟩ := by
  unfold Rows.refers
  rw [cur.rows]
  cases h : d.rows[j]? with
  | none => simp
  | some i =>
    simp only [Option.some.injEq,exists_eq_left']
    rw [←fixed i ⟨n,root⟩]
    cases read : f.sets.val[i.val]? with
    | none => simp [Holds,read]
    | some q =>
      simp [Holds,Rows.keysOf,read]
      constructor
      · rintro ⟨⟨a,b⟩,mem,rfl,rfl⟩
        exact mem
      intro mem
      exact ⟨⟨n,root⟩,mem,rfl,rfl⟩

theorem root_inputs (valid : Routed d) (h : Frontier d f xs)
    {g : graph.Graph} {root : graph.Instance} {a : graph.Algorithm}
    (stored : g.bodies.val[root.val]? = some a)
    (inferred : a.kind = .Inferred)
    {v : alloc.vec.Vec graph.Pattern} (params : g.patterns.val[a.parameters.val]? = some v)
    (required : Cardinality.required v.val = true) {ps : List graph.Pattern}
    (tree : Patterns.Expansion g v.val ps) (space : (Patterns.binders ps).length ≤ Usize.max) :
    ∃ final, exposure.settle.Flow.solve f = .ok final ∧
      (final.clock.failure = none → ∃ answer, ∃ needs : Nat → graph.Name → Bool,
        exposure.rows.Flow.row_inputs final g (some root) = .ok answer ∧
        (∀ j n, needs j n = true ↔ ∃ slot, d.rows[j]? = some slot ∧ Reaches d slot ⟨n,root⟩) ∧
        match answer with
        | none => ∀ j, j < d.rows.length → Rows.inOrder (Patterns.binders ps) (needs j) = []
        | some r => Rows.Current r root a ∧
          Rows.Required (Patterns.binders ps) needs d.rows.length (r.names.val.map (·.val)) ∧
          ∃ ns, Rows.First (r.names.val.map (·.val)) r.first.val ns) := by
  obtain ⟨t,run,ok⟩ := solve valid h
  refine ⟨t,run,fun clean => ?_⟩
  obtain ⟨current,solution⟩ := ok clean
  obtain ⟨r,compute,spec⟩ := Rows.computed t (valid_rows valid current.toCurrent)
    stored inferred params required tree space
  rw [current.rows] at spec
  exact ⟨r,Rows.refers t root,compute,needed current.toCurrent solution root,spec⟩

end RustM4.Access
