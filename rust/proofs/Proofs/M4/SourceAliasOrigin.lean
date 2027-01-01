import Relations.M4.Completion

/-! Consequences of the survey for a clean, unassigned equation.
An alias keeps its target separately from the empty physical output.
The position test ignores interleaved assignment rows. -/

namespace RustM4.Configured.AliasSurvey

open Aeneas.Std katlang_kernel

private theorem detected_valid {g refs m owner level out rows xs}
    (uses : Roles.Uses g refs m owner level out rows xs)
    {r : scope.Row} (mem : r ∈ rows) {p : overlay.Place}
    (get : refs.map.places.val[r.value.val]? = some p) :
    p.detected.val < g.nodes.val.length := by
  induction uses with
  | none => cases mem
  | next source ready _ _ _ ih =>
    rcases List.mem_cons.mp mem with same | tail
    · subst r
      cases Option.some.inj (source.symm.trans get)
      exact ready.node
    · exact ih tail

/-- An unrelated target cannot justify a role, even when it points to
another node in bounds. All three addresses must be valid. -/
theorem source_alias_origin {s g refs m} (survey : Completion.Survey s g refs m)
    {k : signature.Key} {eq : signature.Equation} {b : graph.Algorithm}
    {l : scope.Level} {t : graph.Node} {ref runtime}
    (read : s.system.equations.val[k.val]? = some eq)
    (body : g.bodies.val[eq.owner.val]? = some b)
    (level : refs.scopes.levels.val[eq.owner.val]? = some l)
    (ordinary : b.assignment = none) (clean : refs.facts.recovered.entries.val = [])
    (kind : b.kind = .Alias t ref runtime) :
    Ownership.containsRows g b.output [] ∧ t.val < g.nodes.val.length ∧
    ∃ (raw : graph.Node) (p q : overlay.Place) (xs : List Roles.Read), ∃ recorded,
      l.written.val.filter (fun r => match r.position with
        | .Output _ => true | _ => false) = [⟨raw,eq.owner,.Output 0#usize⟩] ∧
      raw.val < g.nodes.val.length ∧ p.detected.val < g.nodes.val.length ∧
      refs.map.places.val[raw.val]? = some p ∧
      refs.map.places.val[p.detected.val]? = some q ∧ q.rewritten = t ∧
      Roles.Uses g refs m eq.owner l [t] l.written.val xs ∧
      s.system.rows.val[eq.owner.val]? = some recorded ∧ recorded.val = xs.map Prod.fst ∧
      ∀ pair ∈ xs, ∃ u, s.system.uses.val[pair.1.val]? = some u ∧ u.role = pair.2 ∧
        (∀ e, g.nodes.val[pair.1.val]? = some e → Roles.bare e.term = true →
          u.callee = Roles.callee g refs pair.1) := by
  obtain ⟨_,_,recorded,hb,hl,get,rows,_⟩ := survey k eq read
  cases Option.some.inj (body.symm.trans hb)
  cases Option.some.inj (level.symm.trans hl)
  obtain ⟨out,xs,physical,transport,entries,checked⟩ := rows ordinary clean
  rw [kind] at transport
  obtain ⟨rfl,valid,⟨raw,p,q,one,bound,source,detected,result⟩,uses⟩ := transport
  have written : (⟨raw,eq.owner,.Output 0#usize⟩ : scope.Row) ∈ l.written.val := by
    have h := List.mem_singleton_self (⟨raw,eq.owner,.Output 0#usize⟩ : scope.Row)
    rw [← one] at h
    exact (List.mem_filter.mp h).1
  exact ⟨physical,valid,raw,p,q,xs,recorded,one,bound,detected_valid uses written source,
    source,detected,result,uses,get,entries,checked⟩

end RustM4.Configured.AliasSurvey
