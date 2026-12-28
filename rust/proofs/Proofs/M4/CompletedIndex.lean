import Relations.M4.FinalHeads
import Proofs.M4.Remap
import Proofs.M4.UniqueDemand

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {j : Usize}
variable {ids : List graph.Instance} {sizes : List Nat}

theorem update_all (tail : s.order.val.drop j.val = ids) (aligned : Aligned s.captures)
    (dir : Directory g s) (flags : s.indexed.val.length = g.patterns.val.length)
    (cost : List.Forall₂ (HeadWidth g) ids sizes)
    (space : s.captures.entries.val.length + sizes.sum ≤ Usize.max) :
    ∃ t, remap s g j = .ok (done t) ∧ Aligned t.captures ∧ Reindexed g s t ids := by
  induction cost generalizing j s with
  | nil =>
    exact ⟨s,mapped (List.getElem?_eq_none (List.drop_eq_nil_iff.mp tail)),aligned,
      rfl,dir,fun _ => id,by simp⟩
  | @cons i size xs ys one _ ih =>
    obtain ⟨a,ps,body,expanded,rfl,_⟩ := one
    have inRange : a.parameters.val < s.indexed.val.length := by
      obtain ⟨_,store,_⟩ := expanded
      rw [flags]
      exact (List.getElem?_eq_some_iff.mp store).choose
    have bit := List.getElem?_eq_getElem inRange
    obtain ⟨next,later⟩ := Lifting.advance s.order tail
    simp only [List.sum_cons] at space
    obtain ⟨index,step,valid,size,ok⟩ := mark_head aligned dir bit expanded (by omega)
    let u := {flag s a.parameters with captures := index}
    obtain ⟨t,run,good,updated⟩ :=
      ih (s := u) (j := RustM3.Layout.inc j) later valid ok
        (by simp [u,flag,RustM3.write_val,flags]) (by simp [u];omega)
    refine ⟨t,?_,good,?_,updated.directory,?_,?_⟩
    · rw [mapping next body bit,step,bind_ok]
      exact run
    · exact updated.fixed
    · exact fun _ old => updated.original _ (flag_before old _)
    · intro k b member stored
      rcases List.mem_cons.mp member with rfl | rest
      · rw [body] at stored
        cases stored
        exact updated.original _ (flag_at inRange)
      exact updated.current k b rest stored

theorem update (aligned : Aligned s.captures) (dir : Directory g s)
    (flags : s.indexed.val.length ≤ g.patterns.val.length)
    (cost : List.Forall₂ (HeadWidth g) s.order.val sizes)
    (space : s.captures.entries.val.length + sizes.sum ≤ Usize.max) :
    ∃ t, scope.Scopes.complete s g = .ok t ∧ Aligned t.captures ∧ Updated g s t s.order.val := by
  obtain ⟨levels,build,size⟩ := new_levels g s rfl
  obtain ⟨sites,init,whereAt⟩ := new_sites g s.sites
  obtain ⟨bits,base,directory,length,prior⟩ := pad dir (Nat.add_sub_of_le flags)
  let u := {s with levels := levels,sites := sites,indexed := bits}
  have extended : scope.Scopes.extend s g = .ok u := by
    simp [scope.Scopes.extend,build,padded,init,base,u]
  obtain ⟨t,last,good,updated⟩ := update_all (s := u) (j := 0#usize)
    (by simp [u]) aligned directory length cost space
  have ls : t.levels = levels := by rw [updated.fixed]
  have atSites : t.sites = sites := by rw [updated.fixed]
  refine ⟨t,?_,good,by rw [ls,size],by rw [atSites,whereAt],?_,updated.directory,
    fun i old => updated.original i (prior i old),updated.current⟩
  · unfold remap done at last
    simp [scope.Scopes.complete,extended,last]
  rw [ls,atSites]
  exact updated.fixed

end RustM4.Ownership
