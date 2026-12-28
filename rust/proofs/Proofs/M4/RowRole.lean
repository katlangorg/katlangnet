import Proofs.M4.RoleAt

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

variable {g : graph.Graph} {refs : References} {n : graph.Node} {out : List graph.Node}
variable {i : graph.Instance} {a : graph.Algorithm} {l : scope.Level} {e : graph.Expression}

theorem single_row {id : graph.Rows} (rows : Ownership.containsRows g id out) :
    ∃ o, graph.Graph.only g id = .ok o ∧ o.isSome = decide (out.length = 1) := by
  obtain ⟨v,read,rfl⟩ := Ownership.source_rows rows
  rw [graph.Graph.only,read,bind_ok]
  by_cases count : v.val.length = 1
  · have one : Slice.len v = 1#usize := UScalar.eq_of_val_eq (by simpa using count)
    simp [one,fetch,count]
  · simp [count]

theorem row_role (valid : Present g refs n) (read : g.nodes.val[n.val]? = some e)
    (level : refs.scopes.levels.val[i.val]? = some l) (stored : g.bodies.val[i.val]? = some a)
    (rows : Ownership.containsRows g a.output out) :
    roles.References.row_role refs g i n = .ok (row g refs i l out n e.term) := by
  obtain ⟨o,arity,one⟩ := single_row rows
  have found : scope.Scopes.level refs.scopes i = .ok l := by simp [scope.Scopes.level,fetch,level]
  have get := (Admit.body_iff g _ _).mpr stored
  have raw := source valid.place
  simp only [roles.References.row_role,(Admit.expr_iff g _ _).mpr read,bind_ok,form,row]
  cases b : bare e.term with
  | false => simp
  | true =>
    cases how : l.ingress with
    | none =>
      simp [found,how,get,arity,one]
      split_ifs <;> simp_all
    | some tag =>
      cases tag <;> try solve
        | simp [found,how,get,arity,one]
          split_ifs <;> simp_all
      simp [found,how,callable valid,raw,original]
      cases h : written refs.map n with
      | none => simp [top]
      | some v =>
        simp [scope.Scopes.site,fetch]
        cases present : (callee g refs n).isSome
        · simp
        obtain ⟨o,reach⟩ : ∃ o, refs.scopes.sites.val[v.val]? = o := ⟨_,rfl⟩
        rcases o with _|(_|site)
        · simp [reach,top]
        · simp [reach,top]
        by_cases here : site.container = i
        · simp [reach,top,here]
        · have apart : ¬site.container.val = i.val := fun h => here (UScalar.eq_of_val_eq h)
          simp [reach,top,here,apart]

end RustM4.Roles
