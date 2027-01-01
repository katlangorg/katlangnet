import Proofs.M4.SourceSheetSignatureCostReferences
import Proofs.M4.IdleSelection

/-! The nominal dependency graph has one vertex and no edges.
There are no guards to offer to the search. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open Configured.Idle (one end_vec)
open signature.components

abbrev single {α : Type} (x : α) := Configured.Idle.singleton x
abbrev keys := alloc.vec.Vec.deref (single 0#usize)

theorem increment : core.num.Usize.saturating_add 0#usize 1#usize = 1#usize :=
  UScalar.eq_of_val_eq (by rw [RustM3.add_val _ _ (by have := RustM2.room; simp; omega)]; simp)

theorem singleIter {α : Type} (x : α) :
    ∃ j, core.slice.iter.IteratorSliceIter.next ⟨alloc.vec.Vec.deref (single x),0⟩ =
      .ok (some x,j) ∧ core.slice.iter.IteratorSliceIter.next j = .ok (none,j) := by
  obtain ⟨j,go,stop⟩ := RustM2.more (it := ⟨alloc.vec.Vec.deref (single x),0⟩)
    (x := x) (xs := []) (by simp [Rest,single,Configured.Idle.singleton])
  exact ⟨j,go,exhausted stop⟩

theorem singleIndex {α : Type} (x : α) :
    let step := core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α)
    ∃ j, step ⟨⟨alloc.vec.Vec.deref (single x),0⟩,0#usize⟩ = .ok (some (0#usize,x),j) ∧
      step j = .ok (none,j) := by
  obtain ⟨j,go,stop,_⟩ := advance (it := ⟨⟨alloc.vec.Vec.deref (single x),0⟩,0#usize⟩)
    (p := x) (ps := []) (by simp [Rest,single,Configured.Idle.singleton])
    (by have := RustM2.room; simp; omega)
  exact ⟨j,go,last stop⟩

theorem singleGet {α : Type} (x : α) :
    (alloc.vec.Vec.deref (single x)).val[(0#usize : Usize).val]? = some x := rfl

theorem singleLen {α : Type} (x : α) : alloc.vec.Vec.len (single x) = 1#usize := rfl

theorem singleEdit {α : Type} (x : α) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.deref_mut (single x)).1 0#usize =
        .ok (some x,(single x).slice.set_opt 0#usize) :=
  RustM3.update _ _

theorem singleWrite {α : Type} (x y : α) :
    (alloc.vec.Vec.deref_mut (single x)).2 ((single x).slice.set_opt 0#usize (some y)) =
      single y := by
  apply alloc.vec.Vec.ext
  exact (RustM3.write_val (single x) 0#usize y).trans rfl

variable {y : signature.System} {own : graph.Patterns} {b : Bool}

theorem equation (eq : y.equations = single (nominal own b)) :
    signature.System.equation y 0#usize = .ok (nominal own b) := by
  simp only [signature.System.equation,eq,fetch,singleGet,bind_ok]

theorem domain {d} (eq : y.equations = single (nominal own b))
    (run : Domain.of y keys = .ok d) :
    d.keys = single 0#usize ∧ d.links = alloc.vec.Vec.new _ := by
  obtain ⟨_,go,stop⟩ := singleIndex 0#usize
  obtain ⟨_,get,last⟩ := singleIter 0#usize
  obtain ⟨a,new,ok,_,noneAt⟩ := Ownership.empty Unit
  have empty := Ownership.searchable ok _ _ _ (noneAt 0#usize 0#usize)
  simp only [Domain.of,keys,new,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,loop,run⟩ := returned run
  rw [Domain.of_loop0,go] at loop
  simp only [bind_ok,uncurry_apply_pair,one,equation eq,core.slice.Slice.iter] at loop
  obtain ⟨⟨_,_⟩,_,loop⟩ := returned loop
  simp only [uncurry_apply_pair,nominal] at loop
  rw [Domain.of_loop0_loop0,exhausted (end_vec signature.Read)] at loop
  simp only [bind_ok,uncurry_apply_pair] at loop
  rw [Domain.of_loop0,stop,bind_ok] at loop
  cases Result.ok_injective loop
  simp only [uncurry_apply_pair] at run
  rw [Domain.of_loop1,get] at run
  simp only [bind_ok,uncurry_apply_pair,empty,core.option.Option.is_some,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte] at run
  rw [Domain.of_loop1,last,bind_ok] at run
  simp only [uncurry_apply_pair,bind_ok] at run
  cases Result.ok_injective run
  exact ⟨rfl,rfl⟩

private def blank : Edges := ⟨single (alloc.vec.Vec.new _)⟩

private theorem adjacency : Edges.new keys = .ok blank := by
  obtain ⟨_,go,stop⟩ := singleIter 0#usize
  rw [Edges.new,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,
    Edges.new_loop,go]
  simp only [bind_ok,uncurry_apply_pair,one]
  rw [Edges.new_loop,stop]
  simp [blank,single]

private theorem edges {d : Domain} (eq : y.equations = single (nominal own b))
    (list : d.keys = single 0#usize) (flags choice) :
    Domain.edges d y flags choice = .ok blank := by
  obtain ⟨_,go,stop⟩ := singleIndex 0#usize
  obtain ⟨_,get,last⟩ := singleIndex (alloc.vec.Vec.new Usize)
  simp only [Domain.edges,list,adjacency,bind_ok,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [Domain.edges_loop0,go]
  simp only [bind_ok,uncurry_apply_pair,equation eq,core.slice.Slice.iter,nominal]
  rw [Domain.edges_loop0_loop0,exhausted (end_vec signature.Read)]
  simp only [bind_ok,uncurry_apply_pair]
  rw [Domain.edges_loop0,stop]
  simp only [bind_ok,uncurry_apply_pair,blank]
  rw [Domain.edges_loop1,get]
  simp only [bind_ok,uncurry_apply_pair,core.slice.Slice.iter]
  rw [Domain.edges_loop1_loop0,exhausted (end_vec Usize)]
  simp only [bind_ok,uncurry_apply_pair]
  rw [Domain.edges_loop1,last]
  simp

private def start : Vertex := ⟨none,0#usize,none⟩
private def active : Vertex := ⟨some 0#usize,0#usize,none⟩
private def done : Vertex := ⟨some 0#usize,0#usize,some 0#usize⟩

private theorem beginDfs : ∃ w, Dfs.new keys = .ok w ∧ w.vertices = single start ∧
    w.next = 0#usize ∧ w.groups = 0#usize ∧ Stack w.work [] ∧ Stack w.path [] := by
  obtain ⟨_,go,stop⟩ := singleIter 0#usize
  obtain ⟨_,init,h⟩ := Stack.fresh Usize
  obtain ⟨_,new,q⟩ := Stack.fresh Step
  rw [Dfs.new,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,
    Dfs.new_loop,go]
  simp only [bind_ok,uncurry_apply_pair,one]
  rw [Dfs.new_loop,stop]
  simp only [bind_ok,uncurry_apply_pair,init,new]
  exact ⟨_,rfl,rfl,rfl,rfl,q,h⟩

private theorem visit {w : Dfs} (oneV : w.vertices = single start)
    (first : w.next = 0#usize) (nil : w.groups = 0#usize)
    (work : Stack w.work []) (path : Stack w.path []) :
    ∃ r, Dfs.visit w 0#usize blank = .ok r ∧ r.vertices = single done ∧ r.groups = 1#usize := by
  have room : ([] : List Nat).length < Usize.max := by have := RustM2.room; simp; omega
  obtain ⟨_,p,z⟩ := Stack.push path 0#usize room
  obtain ⟨_,a,b⟩ := Stack.push work (.Scan 0#usize 0#usize) room
  obtain ⟨_,c,d⟩ := Stack.pop b
  obtain ⟨_,e,_⟩ := Stack.pop z
  have edit := singleEdit start
  have write := singleWrite start active
  have edit' := singleEdit active
  simp only [alloc.vec.Vec.deref_mut,active,start] at edit write edit'
  simp only [Dfs.visit,Dfs.enter,oneV,first,lift,bind_ok,uncurry_apply_pair,edit,
    increment,write,p,a,start,alloc.vec.Vec.deref_mut]
  rw [Dfs.visit_loop]
  simp only [c,bind_ok,uncurry_apply_pair,Dfs.scan,blank,Edges.next,fetch,singleGet,
    Dfs.at]
  simp [Dfs.finish,nil]
  rw [Dfs.finish_loop]
  simp only [e,bind_ok,uncurry_apply_pair,lift,edit',↓reduceIte,increment,alloc.vec.Vec.deref_mut]
  rw [Dfs.visit_loop]
  simp only [Stack.nil d,bind_ok,uncurry_apply_pair]
  exact ⟨_,rfl,rfl,rfl⟩

private theorem collect {d : Domain} {w : Dfs} {r : Partition}
    (list : d.keys = single 0#usize) (first : w.vertices = single done)
    (count : w.groups = 1#usize) (run : Dfs.collect w d = .ok r) :
    r.groups = single (single 0#usize) := by
  obtain ⟨_,go,stop⟩ := singleIndex done
  rw [Dfs.collect,Dfs.collect_loop0] at run
  simp [count,one] at run
  rw [Dfs.collect_loop0] at run
  have full : alloc.vec.Vec.len (single (alloc.vec.Vec.new signature.Key)) = 1#usize := rfl
  simp only [count,full,lt_self_iff_false,↓reduceIte,bind_ok,uncurry_apply_pair,first,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at run
  obtain ⟨_,_,run⟩ := returned run
  rw [Dfs.collect_loop1,go] at run
  have edit := singleEdit (alloc.vec.Vec.new signature.Key)
  simp only [alloc.vec.Vec.deref_mut] at edit
  simp only [done,bind_ok,uncurry_apply_pair,lift,alloc.vec.Vec.deref_mut,edit,Domain.key,
    list,fetch,singleGet,one] at run
  obtain ⟨⟨_,_⟩,loop,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,loop⟩ := returned loop
  simp only [uncurry_apply_pair] at loop
  rw [Dfs.collect_loop1,stop] at loop
  simp only [bind_ok,uncurry_apply_pair] at loop
  cases Result.ok_injective loop
  cases Result.ok_injective run
  exact singleWrite _ _

theorem groups {d : Domain} {r : Partition} {flags choice}
    (eq : y.equations = single (nominal own b)) (list : d.keys = single 0#usize)
    (run : Domain.groups d y flags choice = .ok r) :
    r.groups = single (single 0#usize) := by
  obtain ⟨w,new,first,zero,nil,work,path⟩ := beginDfs
  obtain ⟨v,visited,result,count⟩ := visit first zero nil work path
  obtain ⟨_,go,stop⟩ := singleIndex 0#usize
  simp only [Domain.groups,edges eq list,list,new,bind_ok,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at run
  rw [Domain.groups_loop,go] at run
  simp only [bind_ok,uncurry_apply_pair,Dfs.at,first,fetch,singleGet] at run
  simp [start,visited] at run
  rw [Domain.groups_loop,stop] at run
  simp only [bind_ok,uncurry_apply_pair] at run
  exact collect list result count run

end RustM4.Sheet.SourceSheetSignatureCost
