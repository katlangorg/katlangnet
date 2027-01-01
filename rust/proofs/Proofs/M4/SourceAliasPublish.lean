import Proofs.M4.Transport
import Proofs.M4.Priority
import Proofs.M4.RootSlot
import Relations.M4.WrittenRows

/-! Recover the actual output entries of a call to `Map.publish`.
Follow both bundles. The first can append a row before the second
reads its input, and either bundle can reuse the old rows. -/

namespace RustM4.Configured.AliasTrace

open Aeneas.Std katlang_kernel RustM2 Ownership
open Access.Root (appended)

variable {m : overlay.Map} {g h : graph.Graph} {n : graph.Node}

def Out (m : overlay.Map) (x z : graph.Node) : Prop :=
  ∃ p, m.places.val[x.val]? = some p ∧ z = p.rewritten

private theorem output_of {z} (run : overlay.Map.output m n = .ok z) : Out m n z := by
  unfold overlay.Map.output overlay.Map.at at run
  obtain ⟨p,at_,run⟩ := returned run
  cases Result.ok_injective run
  simp only [fetch,deref_val,bind_ok] at at_
  cases read : m.places.val[n.val]? with
  | none =>
    rw [read] at at_
    simp at at_
  | some q =>
    rw [read] at at_
    cases Result.ok_injective at_
    exact ⟨p,read,rfl⟩

private theorem bundled_loop : ∀ (xs : List graph.Node) (it : core.slice.iter.Iter graph.Node)
    (changed : Bool) (list : alloc.vec.Vec graph.Node) r, Rest it xs →
    overlay.Map.bundle_loop it m changed list = .ok r →
      ∃ ys, r.2.val = list.val ++ ys ∧ List.Forall₂ (Out m) xs ys ∧
        (r.1 = false → changed = false ∧ ys = xs) := by
  intro xs
  induction xs with
  | nil =>
    intro it changed list r pending run
    rw [overlay.Map.bundle_loop.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨[],by simp,.nil,fun h => ⟨h,rfl⟩⟩
  | cons z zs ih =>
    intro it changed list r pending run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.bundle_loop.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨o,out,run⟩ := returned run
    obtain ⟨d,flag,run⟩ := returned run
    obtain ⟨w,push,run⟩ := returned run
    obtain ⟨ys,value,pairs,same⟩ := ih next d w r later run
    refine ⟨o :: ys,by rw [value,appended push]; simp,.cons (output_of out) pairs,fun quiet => ?_⟩
    obtain ⟨still,rfl⟩ := same quiet
    subst still
    split at flag
    · simp at flag
    next ne =>
      cases Result.ok_injective flag
      exact ⟨rfl,by rw [show o = z from UScalar.eq_of_val_eq (by simpa using ne)]⟩

private theorem bundled {r q} (run : overlay.Map.bundle m g r = .ok (q,h)) :
    ∃ v w, g.rows.val[r.val]? = some v ∧ h.rows.val[q.val]? = some w ∧
      List.Forall₂ (Out m) v.val w.val ∧ g.rows.val <+: h.rows.val ∧ h.nodes = g.nodes ∧
        h.bodies = g.bodies := by
  unfold overlay.Map.bundle graph.Graph.bundle_items at run
  obtain ⟨items,found,run⟩ := returned run
  simp only [fetch,deref_val,bind_ok] at found
  cases read : g.rows.val[r.val]? with
  | none =>
    rw [read] at found
    simp at found
  | some v =>
    rw [read] at found
    dsimp only at found
    cases Result.ok_injective found
    obtain ⟨it,start,run⟩ := returned run
    have pending : Rest it v.val := by
      unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at start
      cases Result.ok_injective start
      simpa only [deref_val] using rest_start v.deref
    obtain ⟨⟨c,list⟩,loop,run⟩ := returned run
    obtain ⟨ys,value,pairs,same⟩ := bundled_loop v.val it false _ _ pending loop
    have value : list.val = ys := by simpa using value
    simp only [uncurry_apply_pair] at run
    split at run
    · unfold graph.Graph.bundle at run
      obtain ⟨rs,push,run⟩ := returned run
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have rows := appended push
      exact ⟨v,list,rfl,by simp [rows],value ▸ pairs,⟨[list],rows.symm⟩,rfl,rfl⟩
    next quiet =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨_,rfl⟩ := same (by simpa using quiet)
      exact ⟨v,v,rfl,read,pairs,List.prefix_refl _,rfl,rfl⟩

private theorem kept {i : Nat} {xs ys : List α} {x : α}
    (prior : xs <+: ys) (found : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨_,rfl⟩ := prior
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]

def RowsAt (g : graph.Graph) (id : graph.Instance) (ns : List graph.Node) : Prop :=
  ∃ x, g.bodies.val[id.val]? = some x ∧ containsRows g x.output ns

/-- Publishing an assignment holder cannot change the owner's output.
The holder's own right side can already have been replaced. -/
theorem source_other_rows {id holder : graph.Instance} {ns}
    (other : id ≠ holder) (prior : RowsAt g id ns)
    (run : overlay.Map.publish m g holder = .ok h) : RowsAt h id ns := by
  obtain ⟨x,owner,v,read,rfl⟩ := prior
  unfold overlay.Map.publish at run
  obtain ⟨a,call,run⟩ := returned run
  have body := (Admit.body_iff _ _ _).mp call
  obtain ⟨⟨r,g1⟩,one,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨q,g2⟩,two,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_,_,_,_,_,grow,_,bodies⟩ := bundled one
  obtain ⟨_,_,_,_,_,grow2,_,bodies2⟩ := bundled two
  have here : g2.bodies.val[holder.val]? = some a := by rw [bodies2,bodies,body]
  rw [Lowering.edit here,bind_ok,uncurry_apply_pair] at run
  cases Result.ok_injective run
  refine ⟨x,?_,v,kept (grow.trans grow2) read,rfl⟩
  rw [Lowering.put_other _ other,bodies2,bodies,owner]

theorem source_publish_rows {id : graph.Instance} {a : graph.Algorithm}
    {xs : List graph.Node} (body : g.bodies.val[id.val]? = some a)
    (rows : containsRows g a.output xs)
    (run : overlay.Map.publish m g id = .ok h) :
    ∃ b ys, h.bodies.val[id.val]? = some b ∧ containsRows h b.output ys ∧
      List.Forall₂ (Out m) xs ys ∧ g.rows.val <+: h.rows.val ∧
      h.nodes = g.nodes ∧ b.kind = a.kind ∧ b.assignment = a.assignment := by
  unfold overlay.Map.publish at run
  rw [Transport.body body,bind_ok] at run
  obtain ⟨⟨r,g1⟩,one,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨q,g2⟩,two,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_,_,_,_,_,grow,same,bodies⟩ := bundled one
  obtain ⟨v,w,old,new,pairs,grow2,same2,bodies2⟩ := bundled two
  obtain ⟨_,read,rfl⟩ := rows
  cases Option.some.inj (old.symm.trans (kept grow read))
  have here : g2.bodies.val[id.val]? = some a := by rw [bodies2,bodies,body]
  rw [Lowering.edit here,bind_ok,uncurry_apply_pair] at run
  cases Result.ok_injective run
  exact ⟨_,_,Lowering.put_self here _,⟨w,new,rfl⟩,pairs,grow.trans grow2,
    same2.trans same,rfl,rfl⟩

end RustM4.Configured.AliasTrace
