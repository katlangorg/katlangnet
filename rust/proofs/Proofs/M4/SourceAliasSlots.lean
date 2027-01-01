import Relations.M4.RoleSequence

/-! A sequence of role writes can revisit a node. Read the final
assignment at each node and prove that every consistent visit has
that role. The callee of a bare reference comes from the same
entry, with the original callee calculation. -/

namespace RustM4.Configured.AliasTrace

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {refs : Roles.References} {m : Roles.Inputs}
  {s z : signature.System} {xs : List Roles.Read} {n : graph.Node}

private theorem untouched (writes : Roles.Weave g refs m s xs z)
    (outside : n ∉ xs.map Prod.fst) : z.uses.val[n.val]? = s.uses.val[n.val]? := by
  induction writes with
  | nil => rfl
  | @step i _ _ _ _ _ _ _ _ update _ ih =>
    rw [List.map_cons,List.mem_cons,not_or] at outside
    have ne : i.val ≠ n.val := fun eq => outside.1 (UScalar.eq_of_val_eq eq.symm)
    obtain ⟨_,_,edited⟩ := update.use
    rw [ih outside.2,edited,List.getElem?_set_ne ne]

/-- Every last visit writes both fields used by the survey. A later
visit to another address cannot change them. -/
theorem source_last_role (writes : Roles.Weave g refs m s xs z)
    (seen : n ∈ xs.map Prod.fst) :
    ∃ k u, (n,k) ∈ xs ∧ z.uses.val[n.val]? = some u ∧ u.role = k ∧
      ∀ e, g.nodes.val[n.val]? = some e → Roles.bare e.term = true →
        u.callee = Roles.callee g refs n := by
  induction writes with
  | nil => simp at seen
  | @step i mode tail before _ _ e _ here update rest ih =>
    by_cases again : n ∈ tail.map Prod.fst
    · obtain ⟨k,u,mem,proof⟩ := ih again
      exact ⟨k,u,List.mem_cons_of_mem _ mem,proof⟩
    rw [List.map_cons,List.mem_cons] at seen
    have same := seen.resolve_right again
    change n = i at same
    subst i
    obtain ⟨u,stored,edited⟩ := update.use
    have low := (List.getElem?_eq_some_iff.mp stored).choose
    refine ⟨mode,Roles.placed g refs m n e.term mode u,List.mem_cons_self,?_,rfl,?_⟩
    · rw [untouched rest again,edited,List.getElem?_set_self low]
    · intro other read bare
      cases Option.some.inj (here.symm.trans read)
      simp [Roles.placed,bare]

/-- No uniqueness of physical addresses is necessary. For each
occurrence in the consumer's list, the complete sequence of writes
must agree on its role. Later passes need preserve just the role and
callee projections of these slots. -/
theorem source_role_slots {reads : List Roles.Read} {final : signature.System}
    (writes : Roles.Weave g refs m s xs z)
    (visited : ∀ p ∈ reads, p ∈ xs)
    (agree : ∀ p ∈ reads, ∀ k, (p.1,k) ∈ xs → k = p.2)
    (later : ∀ p ∈ reads, ∀ u, z.uses.val[p.1.val]? = some u →
      ∃ v, final.uses.val[p.1.val]? = some v ∧ v.role = u.role ∧ v.callee = u.callee) :
    ∀ p ∈ reads, ∃ v, final.uses.val[p.1.val]? = some v ∧ v.role = p.2 ∧
      ∀ e, g.nodes.val[p.1.val]? = some e → Roles.bare e.term = true →
        v.callee = Roles.callee g refs p.1 := by
  intro p mem
  obtain ⟨k,u,atK,atU,role,callee⟩ :=
    source_last_role writes (List.mem_map_of_mem (visited p mem))
  obtain ⟨v,read,same,kept⟩ := later p mem u atU
  exact ⟨v,read,same.trans (role.trans (agree p mem k atK)),
    fun e h bare => kept.trans (callee e h bare)⟩

end RustM4.Configured.AliasTrace
