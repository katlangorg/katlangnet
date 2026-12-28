import Proofs.M4.Assigned

/-! The first visit publishes the actual written fields. A repeated
visit can reuse the class only for the same fields. Reading two
different addresses with the same label therefore implies equality of
the represented fields in either sharing arrangement. -/

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s t : admission.written.Shapes}
  {a b i j x : Usize} {k : catalog.Key} {n m : Nat}

theorem smaller (room : Limit s n) (le : m ≤ n) : Limit s m :=
  ⟨le_trans (Nat.add_le_add_left le _) room.catalog,le_trans (Nat.add_le_add_left le _) room.table⟩

theorem extend_table (ok : Sound g acc s) (h : Extends s t) : Includes s t := by
  intro tag i id was
  obtain ⟨_,keep,_⟩ := ok.accurate _ _ _ was
  exact (h _ _ _ _ keep).1

theorem remember (ok : Sound g acc s) (space : Limit s (1+n))
    (real : Described g acc s a i k) :
    ∃ t, admission.written.Shapes.put s a i k = .ok t ∧
      Sound g acc t ∧ Limit t n ∧ Includes s t ∧ Known t a i := by
  by_cases used : ∃ x, Class s a i x
  · obtain ⟨x,yes⟩ := used
    exact ⟨s,keep_address ok yes real space,ok,smaller space (by omega),.same _,x,yes⟩
  obtain ⟨x,u,put,all,limit,held,grow,others⟩ := store ok.catalog space used k
  have more := extend_table ok grow
  refine ⟨u,put,⟨all,?_⟩,limit,more,x,held.1⟩
  intro tag addr id value
  obtain ⟨l,h⟩ := assigned all
  by_cases eq : tag = a ∧ addr = i
  · obtain ⟨rfl,rfl⟩ := eq
    have same := (h _ _ _ value).symm.trans (h _ _ _ held.1)
    subst id
    exact ⟨k,held,fun _ next => real _ (more.mark next)⟩
  have prior : ∃ prior, Class s tag addr prior := by
    by_contra absent
    have diff : tag ≠ a ∨ addr ≠ i := by
      by_cases e : tag = a
      · exact .inr (fun r => eq ⟨e,r⟩)
      exact .inl e
    exact (others tag addr).mpr ⟨absent,diff⟩ ⟨id,value⟩
  obtain ⟨old,existing⟩ := prior
  have same := (h _ _ _ value).symm.trans (h _ _ _ (more _ _ _ existing))
  subst id
  obtain ⟨uKey,written,desc⟩ := ok.accurate _ _ _ existing
  exact ⟨uKey,grow _ _ _ _ written,fun _ next => desc _ (more.mark next)⟩

theorem zero (g : graph.Graph) (a : Slice host.Access) :
    ∃ s, admission.written.Shapes.new = .ok s ∧ Sound g a s ∧ Limit s Usize.max := by
  obtain ⟨s,read,valid,room,empty⟩ := fresh
  exact ⟨s,read,⟨valid,fun t i x stored => (empty t i ⟨x,stored⟩).elim⟩,room⟩

end RustM4.Written.Keys
