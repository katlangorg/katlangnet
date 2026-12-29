import Proofs.M4.ResourceChoice

/-! Each consumed spelling costs at most one name and one target.
Earlier assignments survive duplicate aliases and an alias identical
to the canonical URL of the resource now being registered. -/

namespace RustM4.SourceImage.Resources

open Aeneas.Std katlang_kernel RustM2

variable {n : graph.Names} {t : Table} {rs : List Resource} {r : Resource}
  {z : Target} {xs : List (Vec U16)} {it : Iter (Vec U16)}

theorem Adding.aliases (stage : Adding n t rs r z) (tail : Rest it xs)
    (eligible : ∀ a ∈ xs, a ∈ r.aliases.val)
    (space : n.words.val.length + xs.length ≤ Usize.max)
    (room : t.entries.val.length + xs.length ≤ Usize.max) :
    ∃ u v, modules.acquire.Loader.new_loop0_loop0 it n t z = .ok (u,v) ∧
      Adding u v rs r z ∧ Words.Embeds n u ∧
      u.words.val.length ≤ n.words.val.length + xs.length ∧
      v.entries.val.length ≤ t.entries.val.length + xs.length ∧
      (∀ a ∈ xs, Has u v a.val) ∧ (∀ w, Has n t w → Has u v w) := by
  induction xs generalizing it n t with
  | nil =>
    rw [modules.acquire.Loader.new_loop0_loop0,exhausted tail]
    exact ⟨n,t,by simp,stage,Words.Embeds.refl _,by simp,by simp,by simp,fun _ h => h⟩
  | cons a xs ih =>
    rw [List.length_cons] at room space ⊢
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨k,b,key,placed⟩ := Words.intern stage.names (by omega) (alloc.vec.Vec.deref a)
    have label : Words.Spells b k (.text a.val) := by simpa using placed.name
    obtain ⟨_,c,ins,next,bound,found,keep⟩ :=
      (stage.later placed.old placed.index).publish label
        (.inr ⟨a,eligible _ (List.mem_cons_self ..),rfl⟩) (by omega)
    have size := placed.size
    obtain ⟨u,v,run,done,old,words,entries,all,stay⟩ :=
      ih next rest (fun x mem => eligible x (List.mem_cons_of_mem _ mem)) (by omega) (by omega)
    refine ⟨u,v,?_,done,placed.old.trans old,by omega,by omega,?_,?_⟩
    · rw [modules.acquire.Loader.new_loop0_loop0,get]
      simp [key,ins,run]
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact stay _ found
      exact all x later
    · rintro w ⟨l,y,read,hit⟩
      exact stay _ (keep _ ⟨l,y,placed.old _ _ read,hit⟩)

end RustM4.SourceImage.Resources
