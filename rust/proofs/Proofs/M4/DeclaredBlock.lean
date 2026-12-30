import Proofs.M4.DeclaredSlot

/-! A call to publish enumerates the original property vector in
order. It appends the owner to this spelling's vector exactly at
each occurrence of the chosen public member. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root RustM2
open katlang_kernel.«structure»

variable {g : graph.Graph} {s : scope.Scopes} {f t : Facts} {id : graph.Instance}
  {n : graph.Name} {m : graph.Member}

private theorem block {ms : List graph.Member} {it : Iter graph.Member} {v}
    (tail : Rest it ms) (read : f.offers.declaring.val[n.val]? = some v)
    (run : Facts.publish_loop it f g s id = .ok t) :
    ∃ w ids, t.offers.declaring.val[n.val]? = some w ∧ w.val = v.val ++ ids ∧
      Issued id (Selected g s f id n) ms ids := by
  induction ms generalizing it f v with
  | nil =>
    rw [Facts.publish_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨v,[],read,(List.append_nil _).symm,.none⟩
  | cons m ms ih =>
    obtain ⟨j,step,rest⟩ := more tail
    rw [Facts.publish_loop,step,bind_ok] at run
    obtain ⟨p,member,run⟩ := returned run
    have entry := (Admit.property_iff g m p).mp member
    obtain ⟨o,answer,run⟩ := returned run
    have select : Selected g s f id n m ↔ p.name = n ∧ o = some m := by
      constructor
      · rintro ⟨q,get,rfl,call⟩
        cases Option.some.inj (entry.symm.trans get)
        exact ⟨rfl,Result.ok_injective (answer.symm.trans call)⟩
      rintro ⟨rfl,rfl⟩
      exact ⟨p,entry,rfl,answer⟩
    cases o with
    | none =>
      obtain ⟨w,ids,get,eq,seen⟩ := ih rest read run
      exact ⟨w,ids,get,eq,.skip (by simp [select]) seen⟩
    | some first =>
      dsimp only at run
      split at run
      · rename_i eq
        obtain ⟨u,put,run⟩ := returned run
        obtain ⟨z,lookup,add⟩ := declared_slot put read
        obtain ⟨w,ids,get,out,seen⟩ := ih (f := {f with offers := u}) rest lookup run
        rw [Selected.offers] at seen
        by_cases same : p.name = n
        · exact ⟨w,id :: ids,get,by simp [out,add,same],.hit (select.mpr ⟨same,by rw [eq]⟩) seen⟩
        exact ⟨w,ids,get,by simp [out,add,same],.skip (by simp [select,same]) seen⟩
      rename_i ne
      obtain ⟨w,ids,get,eq,seen⟩ := ih rest read run
      exact ⟨w,ids,get,eq,.skip (by simp [select,ne]) seen⟩

theorem issued {v} (read : f.offers.declaring.val[n.val]? = some v)
    (run : Facts.publish f g s id = .ok t) :
    ∃ a w ids, g.bodies.val[id.val]? = some a ∧ t.offers.declaring.val[n.val]? = some w ∧
      w.val = v.val ++ ids ∧ Issued id (Selected g s f id n) a.properties.val ids := by
  rw [Facts.publish] at run
  obtain ⟨a,body,run⟩ := returned run
  simp only [core.slice.Slice.iter,bind_ok] at run
  obtain ⟨w,ids,get,eq,seen⟩ := block (ms := a.properties.val) (by simp [Rest]) read run
  exact ⟨a,w,ids,(Admit.body_iff g _ _).mp body,get,eq,seen⟩

end RustM4.Lookup.Census
