import Proofs.M4.SourceSheetExposureFlow
import Proofs.M4.IdleMembers

/-! No property acquires a requirement and there is no row gate.
This uses the empty head of the root. The declaration keeps its
own parameter patterns. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open Configured.Idle (Needs memberTable no_needs)

variable {a : Analysis} {f : exposure.Flow} {w : syntax.Worksheet}

/-- This follows from the *presented* signature of the root. -/
theorem row_inputs {t g l} (post : Solved t g l a w) (root : a.root = some 0#usize) :
    exposure.rows.Flow.row_inputs f a.program (some 0#usize) = .ok none := by
  obtain ⟨_,_,id,x,ps,_,key,get,_,_,head,nil,_⟩ := post.drawn
  have key : a.root = some id := key
  cases Option.some.inj (key.symm.trans root)
  have body : a.program.bodies.val[(0#usize : Usize).val]? = some x := get
  have head : a.program.patterns.val[x.parameters.val]? = some ps := head
  have len : Slice.len (alloc.vec.Vec.deref ps) = 0#usize :=
    UScalar.eq_of_val_eq (by simp [nil])
  have no : signature.shapes.requires a.program x.parameters = .ok false := by
    simp [signature.shapes.requires,graph.Graph.items,fetch,head,len,nil,core.slice.Slice.is_empty]
  simp [exposure.rows.Flow.row_inputs,(Admit.body_iff ..).mpr body,post.kind _ body,no]

private theorem member {i : graph.Member} {p} (h : Quiet a f) (layout : Access.Layout a.program a.scopes)
    (read : a.program.members.val[i.val]? = some p) :
    exposure.settle.Flow.member f a.program i = .ok (alloc.vec.Vec.new _) := by
  obtain ⟨slot,found,_,clean⟩ := h.body p.body (layout.members p (List.mem_of_getElem? read))
  have get : exposure.Flow.set f p.body = .ok slot := by
    simp only [exposure.Flow.set,fetch,deref_val,found,bind_ok]
  rw [exposure.settle.Flow.member,(Admit.property_iff ..).mpr read,bind_ok]
  simp [get,no_needs _ clean]

private theorem table {ps : List graph.Property} {it : Cursor graph.Property} {v z : Vec Needs}
    (h : Quiet a f) (layout : Access.Layout a.program a.scopes) (tail : Rest it.iter ps)
    (atPos : a.program.members.val.drop it.count.val = ps)
    (run : memberTable f a.program it v = .ok z) :
    z.val = v.val ++ List.replicate ps.length (alloc.vec.Vec.new _) := by
  induction ps generalizing it v with
  | nil =>
    rw [memberTable,exposure.settle.Flow.classify_loop,last tail,bind_ok] at run
    cases Result.ok_injective run
    simp
  | cons p ps ih =>
    have room := a.program.members.property
    have length := congrArg List.length atPos
    rw [List.length_drop,List.length_cons] at length
    obtain ⟨j,get,more,inc⟩ := advance tail (by simp only [List.length_cons]; omega)
    have read : a.program.members.val[it.count.val]? = some p := by
      simpa [List.getElem?_drop] using congrArg (fun xs => xs[(0:Nat)]?) atPos
    have next : a.program.members.val.drop j.count.val = ps := by
      rw [inc,←List.drop_drop,atPos]; rfl
    rw [memberTable,exposure.settle.Flow.classify_loop,get,bind_ok] at run
    simp only [uncurry_apply_pair,member h layout read,bind_ok] at run
    obtain ⟨_,add,run⟩ := returned run
    rw [ih more next run,Access.Root.appended add,List.length_cons,List.replicate_succ,
      List.append_assoc]
    rfl

theorem classified {v} (h : Quiet a f) (layout : Access.Layout a.program a.scopes)
    (run : exposure.settle.Flow.classify f a.program = .ok v) :
    v.val = List.replicate a.program.members.val.length (alloc.vec.Vec.new _) := by
  let it : Cursor graph.Property := ⟨⟨alloc.vec.Vec.deref a.program.members,0⟩,0#usize⟩
  have start : Rest it.iter a.program.members.val := by simp [Rest,it]
  simp only [exposure.settle.Flow.classify,core.slice.Slice.iter,bind_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at run
  simpa using table (v := alloc.vec.Vec.new _) h layout start (by simp [it]) run

end RustM4.Sheet.SourceSheetExposure
