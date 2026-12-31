import Proofs.M4.ResourceStart

/-! Resuming a clause builds a second loader from the same input table
and a later name table. If the final names of the first loader are still
in place, the two target indexes are equal, physical positions included.
The proof matches both calls one insertion at a time. The selected
resources alone would not fix a position when a record repeats. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage modules.acquire

namespace SourceRebuiltTargets

open RustM2

/-- An indexed name table with room for `k` more spellings. -/
private def Fits (n : graph.Names) (k : Nat) : Prop :=
  Words.Indexed n ∧ n.words.val.length + k ≤ Usize.max

variable {n m n' m' w : graph.Names} {i j : graph.Name} {k k' : Nat}
  {t u v : scope.Index Target} {z : Target}
  {it : Iter (Vec U16)} {ws : List (Vec U16)}

private theorem interned {s : Slice U16} (fits : Fits n (k + 1))
    (run : graph.Names.intern n s = .ok (i,m)) :
    Fits m k ∧ Words.Embeds n m ∧ Words.Spells m i (.text s.val) := by
  obtain ⟨valid,room⟩ := fits
  obtain ⟨_,_,call,done⟩ := Words.intern valid (by omega) s
  cases Result.ok_injective (call.symm.trans run)
  have size := done.size
  exact ⟨⟨done.index,by omega⟩,done.old,done.name⟩

/-- A spelling has one handle in the table that extends both runs. -/
private theorem handle {x : Words.Word} (valid : Words.Indexed w)
    (left : Words.Embeds n w) (right : Words.Embeds m w)
    (first : Words.Spells n i x) (again : Words.Spells m j x) : j = i :=
  (valid.identifies _ _ _ _ (right _ _ again) (left _ _ first)).mpr rfl

/-- Each alias uses at most one unit of the remaining room. -/
private theorem aliases (rest : Rest it ws) (fits : Fits n (ws.length + k))
    (run : Loader.new_loop0_loop0 it n t z = .ok (m,u)) :
    Fits m k ∧ Words.Embeds n m := by
  induction ws generalizing it n t with
  | nil =>
    rw [Loader.new_loop0_loop0,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨by simpa using fits,Words.Embeds.refl _⟩
  | cons a ws ih =>
    obtain ⟨_,get,tail⟩ := RustM2.more rest
    rw [Loader.new_loop0_loop0,get,bind_ok] at run
    obtain ⟨⟨_,_⟩,call,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    rw [List.length_cons,Nat.add_right_comm] at fits
    obtain ⟨next,old,_⟩ := interned fits call
    obtain ⟨done,more⟩ := ih tail next run
    exact ⟨done,old.trans more⟩

/-- Both runs insert the shared target under the same handles. -/
private theorem same_aliases (rest : Rest it ws)
    (old : Fits n (ws.length + k)) (fresh : Fits m (ws.length + k'))
    (first : Loader.new_loop0_loop0 it n t z = .ok (n',u))
    (again : Loader.new_loop0_loop0 it m t z = .ok (m',v))
    (valid : Words.Indexed w) (left : Words.Embeds n' w) (right : Words.Embeds m' w) :
    v = u := by
  induction ws generalizing it n m t with
  | nil =>
    rw [Loader.new_loop0_loop0,exhausted rest,bind_ok] at first again
    cases Result.ok_injective first
    cases Result.ok_injective again
    rfl
  | cons a ws ih =>
    obtain ⟨_,get,tail⟩ := RustM2.more rest
    rw [Loader.new_loop0_loop0,get,bind_ok] at first again
    obtain ⟨⟨_,_⟩,one,first⟩ := returned first
    obtain ⟨⟨_,_⟩,put,first⟩ := returned first
    obtain ⟨⟨_,_⟩,two,again⟩ := returned again
    obtain ⟨⟨_,_⟩,put',again⟩ := returned again
    rw [List.length_cons,Nat.add_right_comm] at old fresh
    obtain ⟨old,_,here⟩ := interned old one
    obtain ⟨fresh,_,there⟩ := interned fresh two
    cases handle valid ((aliases tail old first).2.trans left)
      ((aliases tail fresh again).2.trans right) here there
    cases Result.ok_injective (put.symm.trans put')
    exact ih tail old fresh first again

variable {g h g' h' : graph.Graph} {cursor next : Cursor Resource} {rs : List Resource}
  {a b a' b' : Vec Bool} {c d c' d' : Vec (Option graph.Unit)}

/-- Unfold the first resource of a returned run. Its target depends only
on the table, the canonical handle and the offered position. -/
private theorem resource {r : Resource} {id : Usize}
    (get : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Resource) cursor = .ok (some (id,r),next))
    (fits : Fits g.names (Resources.count (r::rs)))
    (run : Loader.new_loop0 cursor g t a c = .ok (g',u,a',c')) :
    ∃ url n known fresh tab m v b d, Fits n (r.aliases.val.length + Resources.count rs) ∧
      Words.Embeds g.names n ∧ Words.Spells n url (.text (alloc.vec.Vec.deref r.canonical).val) ∧
      scope.Index.get t url 0#usize = .ok known ∧
      scope.Index.insert t url 0#usize (known.getD ⟨url,id⟩) = .ok (fresh,tab) ∧
      Loader.new_loop0_loop0 ⟨alloc.vec.Vec.deref r.aliases,0⟩ n tab (known.getD ⟨url,id⟩) =
        .ok (m,v) ∧
      Loader.new_loop0 next {g with names := m} v b d = .ok (g',u,a',c') := by
  have bill : Resources.count (r::rs) = r.aliases.val.length + Resources.count rs + 1 := by
    simp [Resources.count]
    omega
  rw [bill] at fits
  rw [Loader.new_loop0,get,bind_ok] at run
  obtain ⟨⟨url,n⟩,call,run⟩ := returned run
  obtain ⟨known,read,run⟩ := returned run
  obtain ⟨target,chosen,run⟩ := returned run
  have eq : target = known.getD ⟨url,id⟩ := by
    cases known <;> exact (Result.ok_injective chosen).symm
  subst target
  obtain ⟨⟨fresh,tab⟩,put,run⟩ := returned run
  obtain ⟨_,start,run⟩ := returned run
  rw [core.slice.Slice.iter] at start
  cases Result.ok_injective start
  obtain ⟨⟨m,v⟩,loop,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  obtain ⟨d,_,run⟩ := returned run
  obtain ⟨room,old,here⟩ := interned fits call
  exact ⟨url,n,known,fresh,tab,m,v,b,d,room,old,here,read,put,loop,run⟩

private theorem resources (rest : Rest cursor.iter rs)
    (len : cursor.count.val + rs.length ≤ Usize.max) (fits : Fits g.names (Resources.count rs))
    (run : Loader.new_loop0 cursor g t a c = .ok (g',u,a',c')) :
    Words.Indexed g'.names ∧ Words.Embeds g.names g'.names := by
  induction rs generalizing cursor g t a c with
  | nil =>
    rw [Loader.new_loop0,last rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨fits.1,Words.Embeds.refl _⟩
  | cons r rs ih =>
    obtain ⟨_,get,tail,count⟩ := RustM4.advance rest len
    rw [List.length_cons] at len
    obtain ⟨_,_,_,_,_,_,_,_,_,room,old,_,_,_,loop,run⟩ := resource get fits run
    obtain ⟨room,grown⟩ := aliases (Lowering.iterates _) room loop
    obtain ⟨valid,more⟩ := ih tail (by omega) room run
    exact ⟨valid,(old.trans grown).trans more⟩

private theorem same_resources (rest : Rest cursor.iter rs)
    (len : cursor.count.val + rs.length ≤ Usize.max)
    (old : Fits g.names (Resources.count rs)) (fresh : Fits h.names (Resources.count rs))
    (first : Loader.new_loop0 cursor g t a c = .ok (g',u,a',c'))
    (again : Loader.new_loop0 cursor h t b d = .ok (h',v,b',d'))
    (kept : Words.Embeds g'.names h'.names) : v = u := by
  induction rs generalizing cursor g h t a b c d with
  | nil =>
    rw [Loader.new_loop0,last rest,bind_ok] at first again
    cases Result.ok_injective first
    cases Result.ok_injective again
    rfl
  | cons r rs ih =>
    obtain ⟨_,get,tail,count⟩ := RustM4.advance rest len
    rw [List.length_cons] at len
    obtain ⟨_,_,_,_,_,_,_,_,_,old,_,here,read,put,loop,first⟩ := resource get old first
    obtain ⟨_,_,_,_,_,_,_,_,_,fresh,_,there,read',put',loop',again⟩ := resource get fresh again
    obtain ⟨one,grown⟩ := aliases (Lowering.iterates _) old loop
    obtain ⟨two,grown'⟩ := aliases (Lowering.iterates _) fresh loop'
    have left := (resources tail (by omega) one first).2.trans kept
    obtain ⟨valid,right⟩ := resources tail (by omega) two again
    cases handle valid (grown.trans left) (grown'.trans right) here there
    cases Result.ok_injective (read.symm.trans read')
    cases Result.ok_injective (put.symm.trans put')
    cases same_aliases (Lowering.iterates _) old fresh loop loop' valid left right
    exact ih tail (by omega) one two first again

/-- A returned constructor runs the resource loop once, from the empty index. -/
private theorem opened {cfg : Settings} {table : modules.source.Inputs} {l : Loader}
    (empty : scope.Index.new Target = .ok t) (call : Loader.new g cfg table = .ok (l,h)) :
    ∃ a c, Loader.new_loop0 (Lowering.enumerated table.resources) g t (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) = .ok (h,l.targets,a,c) := by
  simp only [Loader.new,empty,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_,a,c⟩,run,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  simp only [walk.Pending.new,modules.source.Modules.new,bind_ok] at call
  cases Result.ok_injective call
  exact ⟨a,c,run⟩

end SourceRebuiltTargets

open SourceRebuiltTargets

/-- Two constructions over one input table give the same target index if
the final names of the first are preserved in the second. Settings and
starting name tables can differ, and resources can repeat. -/
theorem source_rebuilt_targets {g h v w : graph.Graph} {s cfg : Settings}
    {table : modules.source.Inputs} {l k : Loader} (first : Loader.new g s table = .ok (l,h))
    (again : Loader.new v cfg table = .ok (k,w))
    (old : Words.Indexed g.names) (fresh : Words.Indexed v.names)
    (room : g.names.words.val.length + Resources.count table.resources.val ≤ Usize.max)
    (space : v.names.words.val.length + Resources.count table.resources.val ≤ Usize.max)
    (kept : Words.Embeds h.names w.names) : k.targets = l.targets := by
  obtain ⟨_,empty,_⟩ := Ownership.empty Target
  obtain ⟨_,_,one⟩ := opened empty first
  obtain ⟨_,_,two⟩ := opened empty again
  exact same_resources (cursor := Lowering.enumerated table.resources) (Lowering.iterates _)
    (by simp [Lowering.enumerated]) ⟨old,room⟩ ⟨fresh,space⟩ one two kept

end RustM4.SourceAdmission
