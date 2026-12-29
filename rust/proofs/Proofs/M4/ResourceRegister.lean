import Proofs.M4.ResourceAliases

namespace RustM4.SourceImage.Resources

open Aeneas.Std katlang_kernel RustM2

variable {n : graph.Names} {t : Table} {rs : List Resource}

theorem Complete.next (state : Complete n t rs) (r : Resource)
    (id : Usize) (pos : id.val = rs.length)
    (space : n.words.val.length + 1 + r.aliases.val.length ≤ Usize.max)
    (room : t.entries.val.length + 1 + r.aliases.val.length ≤ Usize.max) :
    ∃ k names answer z b tab, ∃ (u : graph.Names) (v : Table),
      graph.Names.intern n (alloc.vec.Vec.deref r.canonical) = .ok (k,names) ∧
      scope.Index.get t k 0#usize = .ok answer ∧
      z = (match answer with | some known => known | none => (⟨k,id⟩ : Target)) ∧
      scope.Index.insert t k 0#usize z = .ok (b,tab) ∧
      modules.acquire.Loader.new_loop0_loop0 ⟨alloc.vec.Vec.deref r.aliases,0⟩ names tab z =
        .ok (u,v) ∧ Complete u v (rs ++ [r]) ∧ Words.Embeds n u ∧
      u.words.val.length ≤ n.words.val.length + 1 + r.aliases.val.length ∧
      v.entries.val.length ≤ t.entries.val.length + 1 + r.aliases.val.length := by
  obtain ⟨k,names,key,placed⟩ :=
    Words.intern state.names (by omega) (alloc.vec.Vec.deref r.canonical)
  have size := placed.size
  have label : Words.Spells names k (.text r.canonical.val) := by simpa using placed.name
  obtain ⟨ans,get,start⟩ := (state.later placed.old placed.index).choose
    (r := r) label pos
  obtain ⟨b,tab,ins,stage,bound,canon,_⟩ := start.publish label (.inl rfl) (by omega)
  obtain ⟨u,v,aliases,done,old,words,entries,all,stay⟩ :=
    stage.aliases (it := ⟨alloc.vec.Vec.deref r.aliases,0⟩) (xs := r.aliases.val)
      (by simp [Rest]) (fun _ m => m) (by omega) (by omega)
  refine ⟨k,names,ans,_,b,tab,u,v,key,get,rfl,ins,aliases,
    ⟨done.toEntries,?_⟩,placed.old.trans old,by omega,by omega⟩
  rintro w ⟨x,mem,offers⟩
  rcases List.mem_append.mp mem with prior | here
  · exact done.prior _ ⟨x,prior,offers⟩
  cases List.mem_singleton.mp here
  rcases offers with rfl | ⟨a,known,rfl⟩
  · exact stay _ canon
  exact all a known

end RustM4.SourceImage.Resources
