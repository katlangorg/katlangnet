import Proofs.M4.ProjectionStorage

/-! The positional comparison uses the first declared member's
one row. Only a parameter row scans the stored signature. An
empty member list or output of a different width returns no slot. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

private theorem scan {it : Cursor graph.Pattern} {ps : List graph.Pattern}
    (tail : Rest it.iter ps) (room : it.count.val + ps.length ≤ Usize.max)
    (key : graph.Name) : ∃ o, projection.binding_loop it key = .ok o := by
  induction ps generalizing it with
  | nil =>
    rw [projection.binding_loop,last tail,bind_ok,uncurry_apply_pair]
    exact ⟨none,rfl⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest,step⟩ := RustM4.advance tail room
    simp only [List.length_cons] at room
    have later := ih rest (by omega)
    rw [projection.binding_loop,get,bind_ok,uncurry_apply_pair]
    cases kind : p.kind with
    | Bind b =>
      by_cases yes : b.name = key
      · exact ⟨some it.count,by simp [kind,yes]⟩
      simpa [kind,yes] using later
    | _ => simpa [kind] using later

theorem binding {g : graph.Graph} {id : graph.Instance}
    (table : Stored g) (atId : id.val < g.bodies.val.length) :
    ∃ o, projection.binding g id = .ok o := by
  obtain ⟨b,read,_,props⟩ := body table atId
  simp only [projection.binding,read,fetch,deref_val,bind_ok]
  cases first : b.properties.val[(0#usize).val]? with
  | none => exact ⟨none,rfl⟩
  | some m =>
    obtain ⟨p,member,owner⟩ := property table (props m (List.mem_of_getElem? first))
    obtain ⟨proc,get,valid,_⟩ := body table owner
    obtain ⟨o,single,good⟩ := one table valid.2.1
    simp only [member,get,single,bind_ok]
    cases o with
    | none => exact ⟨none,rfl⟩
    | some row =>
      obtain ⟨e,expr,_⟩ := node table (good row rfl)
      simp only [expr,bind_ok]
      cases e.term with
      | Parameter key =>
        obtain ⟨v,items⟩ := patterns valid.2.2.1
        simp only [items,core.slice.Slice.iter,
          core.iter.traits.iterator.Iterator.enumerate.trait_default,
          core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
        exact scan (it := ⟨⟨v,0⟩,0#usize⟩) (rest_start _) (by simp) key
      | _ => exact ⟨none,rfl⟩

theorem agreement (program : elaboration.Program) (slot : Option Usize) :
    ∃ ok, elaboration.agrees program slot = .ok ok := by
  rw [elaboration.agrees.eq_def]
  cases program with
  | Literal => exact ⟨true,rfl⟩
  | Call proc _ _ => simp only; cases proc.body <;> cases slot <;> exact ⟨_,rfl⟩

end RustM4.DeliveryProof
