import Proofs.M4.Edits
import Proofs.M4.Document

/-! Initial scope allocation constructs body indices and consecutive,
distinct declaration identities even if the body contents agree. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {r : lower.Region}

private theorem scopes {it : Iter raw.Scope} {xs : List raw.Scope} (tail : Rest it xs)
    (g : graph.Graph) (room : g.bodies.val.length + xs.length ≤ Usize.max)
    (space : g.next_identity.val + xs.length ≤ Usize.max)
    (ready : ∀ s ∈ xs, Room r.bundles s.opens ∧ Room r.bundles s.output) :
    ∃ u, bodiesAt r it g = .ok u ∧
      u = {g with bodies := u.bodies, next_identity := u.next_identity} ∧
      u.bodies.val.length = g.bodies.val.length + xs.length ∧
      u.next_identity.val = g.next_identity.val + xs.length ∧
      (∀ j, j < g.bodies.val.length → u.bodies.val[j]? = g.bodies.val[j]?) ∧
      ∀ (i : Nat) s, xs[i]? = some s → ∃ a,
        u.bodies.val[g.bodies.val.length+i]? = some a ∧
        Shell r (g.next_identity.val+i) s a ∧ Empty a := by
  induction xs generalizing it g with
  | nil =>
    rw [bodiesAt,lower.append_loop4,exhausted tail,bind_ok]
    exact ⟨g,rfl,rfl,by simp,by simp,by simp,by simp⟩
  | cons s xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at room space
    obtain ⟨left,right⟩ := ready s (by simp)
    obtain ⟨os,opens,head⟩ := rows_at _ _ left
    obtain ⟨es,outputs,last'⟩ := rows_at _ _ right
    obtain ⟨v,push,eq⟩ := slot g .Inferred (by omega)
    let a := {unused g.next_identity .Inferred with
      block := s.written_block, opens := os, output := es}
    let h := put (reserved g v) (alloc.vec.Vec.len g.bodies) a
    have body : h.bodies.val = g.bodies.val ++ [a] := write_end eq a
    have len : h.bodies.val.length = g.bodies.val.length + 1 := by simp [body]
    have count : h.next_identity.val = g.next_identity.val + 1 :=
      RustM3.Layout.inc_val _ (by omega)
    obtain ⟨u,run,form,bound,ids,stay,all⟩ := ih rest h (by omega) (by omega)
      (fun _ m => ready _ (List.mem_cons_of_mem _ m))
    refine ⟨u,?_,?_,by rw [List.length_cons];omega,by rw [List.length_cons];omega,?_,?_⟩
    · unfold bodiesAt at run ⊢
      rw [lower.append_loop4,get,bind_ok]
      have editAt := edit (at_end eq)
      simpa [push,editAt,opens,outputs] using run
    · rw [form]
      rfl
    · intro k lt
      rw [stay k (by omega),body,List.getElem?_append_left lt]
    · intro k b read
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at read
        subst b
        exact ⟨a,by rw [stay _ (by omega),body];simp,
          ⟨⟨rfl,head,last'⟩,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
      | succ k =>
        obtain ⟨z,atBody,fields,fresh⟩ := all k b read
        rw [show h.bodies.val.length + k = g.bodies.val.length + k.succ by omega] at atBody
        rw [show h.next_identity.val + k = g.next_identity.val + k.succ by omega] at fields
        exact ⟨z,atBody,fields,fresh⟩

theorem distinct {a b s z i j first}
    (l : Shell r (first+i) s a) (h : Shell r (first+j) z b) :
    a.identity = b.identity ↔ i = j := by
  rw [UScalar.eq_equiv,l.2.1,h.2.1,Nat.add_right_inj]

theorem initial_keep {u : graph.Unit} {g : graph.Graph} {t : Slice U16} {d : raw.Document}
    (index : Words.Indexed g.names) (fits : FitsTables u g t d)
    (bounds : FitsBodies (baseOf u g) g.next_identity.val d.tree) :
    ∃ h, Existing g h ∧ Rebased (baseOf u g) t d h ∧ Words.Indexed h.names ∧ Words.Embeds g.names h.names ∧
      h.names.words.val.length ≤ g.names.words.val.length + d.tree.nodes.val.length + headCount d ∧
      h.bodies.val.length = g.bodies.val.length + d.tree.bodies.val.length ∧
      h.next_identity.val = g.next_identity.val + d.tree.bodies.val.length ∧
      h.members = g.members ∧ Bodies (baseOf u g) g.next_identity.val d.tree h ∧
      (∀ (i : Nat) s, d.tree.bodies.val[i]? = some s →
        ∃ a, h.bodies.val[g.bodies.val.length+i]? = some a ∧ Empty a) ∧
      (∀ j, j < g.bodies.val.length → h.bodies.val[j]? = g.bodies.val[j]?) ∧
      Sizes g h d.tree ∧ lower.append u t d g =
        (do
          let c ← declareAt (baseOf u g) t d.tree (enumerated d.tree.bodies) h
          Result.ok (baseOf u g,c)) := by
  obtain ⟨a,kept,rebased,ok,e,size,bodies,members,ids,sizes,run⟩ := tables_keep index fits
  obtain ⟨h,body,frame,count,next,stay,all⟩ :=
    scopes (iterates d.tree.bodies) a (by rw [bodies];exact bounds.addresses)
      (by rw [ids];exact bounds.identities) bounds.edges
  rw [bodies] at count stay all
  rw [ids] at next all
  have names : h.names = a.names := by rw [frame]
  refine ⟨h,?_,?_,by rwa [names],by rwa [names],by rwa [names],count,next,
    by rw [frame];exact members,?_,?_,stay,?_,?_⟩
  · rw [frame]
    exact ⟨kept.rows,kept.heads⟩
  · rw [frame]
    exact ⟨rebased.nodes,rebased.rows,rebased.links,rebased.heads⟩
  · intro i s read
    obtain ⟨b,atB,fields,_⟩ := all i s read
    exact ⟨b,atB,fields⟩
  · intro i s read
    obtain ⟨b,atB,_,empty⟩ := all i s read
    exact ⟨b,atB,empty⟩
  · rw [frame]
    exact ⟨sizes.nodes,sizes.rows,sizes.patterns⟩
  · rw [run,body,bind_ok]

theorem initial {u : graph.Unit} {g : graph.Graph} {t : Slice U16} {d : raw.Document}
    (index : Words.Indexed g.names) (fits : FitsTables u g t d)
    (bounds : FitsBodies (baseOf u g) g.next_identity.val d.tree) :
    ∃ h, Rebased (baseOf u g) t d h ∧ Words.Indexed h.names ∧ Words.Embeds g.names h.names ∧
      h.names.words.val.length ≤ g.names.words.val.length + d.tree.nodes.val.length + headCount d ∧
      h.bodies.val.length = g.bodies.val.length + d.tree.bodies.val.length ∧
      h.next_identity.val = g.next_identity.val + d.tree.bodies.val.length ∧
      h.members = g.members ∧ Bodies (baseOf u g) g.next_identity.val d.tree h ∧
      (∀ (i : Nat) s, d.tree.bodies.val[i]? = some s →
        ∃ a, h.bodies.val[g.bodies.val.length+i]? = some a ∧ Empty a) ∧
      (∀ j, j < g.bodies.val.length → h.bodies.val[j]? = g.bodies.val[j]?) ∧
      Sizes g h d.tree ∧ lower.append u t d g =
        (do
          let c ← declareAt (baseOf u g) t d.tree (enumerated d.tree.bodies) h
          Result.ok (baseOf u g,c)) := by
  obtain ⟨h,_,result⟩ := initial_keep index fits bounds
  exact ⟨h,result⟩

end RustM4.Lowering
