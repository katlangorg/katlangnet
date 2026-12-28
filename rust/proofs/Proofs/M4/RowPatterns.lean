import Proofs.M4.RowSource
import Proofs.M4.Cardinality
import Proofs.M4.Priority

/-! Recover the row signature from its actual decoder. Reusing an
indexed name takes no room. Each distinct entry refers to an existing
word in the graph, even if a nested group occurs several times. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {spell : graph.Name → KatLang.Ident}
  {xs ps : List graph.Pattern} {qs : List KatLang.ParameterPattern}

theorem flattened (h : HostTree.Parameters g spell xs qs) :
    ∃ ys, Patterns.Expansion g xs ys := by
  induction h with
  | nil => exact ⟨_,.empty⟩
  | capture kind _ _ _ tail =>
    obtain ⟨_,after⟩ := tail
    exact ⟨_,.node (by simp [Patterns.Contents,Patterns.child,kind]) .empty after⟩
  | sequence kind get _ _ a b | list kind get _ _ a b | unpacking kind get _ _ a b =>
    obtain ⟨_,inside⟩ := a
    obtain ⟨_,after⟩ := b
    exact ⟨_,.node (by simp only [Patterns.Contents,Patterns.child,kind]; exact ⟨_,get,rfl⟩)
      inside after⟩

private theorem distinct (names : List graph.Name) : names.eraseDups.Nodup := by
  suffices ∀ n, ∀ xs : List graph.Name, xs.length = n → xs.eraseDups.Nodup from this _ names rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ys len
    subst n
    cases ys
    case nil => simp
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨by simp [List.mem_eraseDups],ih _ ?_ _ rfl⟩
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem fits (h : HostTree.Parameters g spell xs qs) (tree : Patterns.Expansion g xs ps) :
    (Patterns.binders ps).length ≤ Usize.max := by
  have one : (Patterns.binders ps).Nodup := distinct _
  have sub : (Patterns.binders ps).map UScalar.val ⊆ List.range g.names.words.val.length := by
    intro i mem
    obtain ⟨n,here,rfl⟩ := List.mem_map.mp mem
    have spellAt := knownPatterns h tree n (List.mem_eraseDups.mp here)
    change (g.names.words.val[n.val]?).map _ = some _ at spellAt
    apply List.mem_range.mpr
    by_contra! beyond
    rw [List.getElem?_eq_none beyond] at spellAt
    contradiction
  have size := (one.map (f := UScalar.val) (fun _ _ eq => UScalar.eq_of_val_eq eq)).length_le_of_subset sub
  simp only [List.length_map,List.length_range] at size
  exact size.trans g.names.words.property

theorem saved_head {f : exposure.Flow} {id : graph.Instance} {r : exposure.rows.RowInputs}
    (run : exposure.rows.Flow.row_inputs f g (some id) = .ok (some r)) :
    ∃ a, g.bodies.val[id.val]? = some a ∧ a.kind = .Inferred ∧
      signature.shapes.requires g a.parameters = .ok true := by
  rw [exposure.rows.Flow.row_inputs] at run
  obtain ⟨a,read,run⟩ := returned run
  obtain ⟨b,kind,run⟩ := returned run
  cases b with
  | false => cases Result.ok_injective run
  | true =>
    have inferred : a.kind = .Inferred := by
      cases eq : a.kind <;> simp [eq] at kind ⊢
    rw [ite_eq_left rfl] at run
    obtain ⟨needed,ask,run⟩ := returned run
    cases needed with
    | false => cases Result.ok_injective run
    | true => exact ⟨a,(Admit.body_iff ..).mp read,inferred,ask⟩

end RustM4.Rows
