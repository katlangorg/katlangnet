import Proofs.M4.OperandCore
import Proofs.M4.ShellTree

/-! Indexed writes change one slot. Extending an argument list
loads its operands from the current source bundle on every step.
Grouping a single expression can copy its operand addresses. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

theorem bundle (call : raw.Tree.bundle a = .ok (out,b)) : Change a b := by
  rw [raw.Tree.bundle] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨le_rfl,fun ok => ⟨ok.nodes,?_,ok.links,ok.grace⟩⟩
  intro ys mem
  change ys ∈ v.val at mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with seen | rfl
  · exact ok.rows _ seen
  simp [alloc.vec.Vec.new]

theorem chain (call : raw.Tree.chain a = .ok (id,b)) : Change a b := by
  rw [raw.Tree.chain] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨le_rfl,fun ok => ⟨ok.nodes,ok.rows,?_,ok.grace⟩⟩
  intro ys mem
  change ys ∈ v.val at mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with seen | rfl
  · exact ok.links _ seen
  simp [alloc.vec.Vec.new]

theorem put (call : raw.Tree.put a out n = .ok b) (inside : Safe a → Inside a n) :
    Change a b := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (Vec raw.Node)) a.bundles.slice out =
      .ok (a.bundles.val[out.val]?,a.bundles.slice.set_opt out) := RustM3.update _ _
  simp only [raw.Tree.put,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bundles.val[out.val]? with
  | none => simp [hit] at call
  | some v =>
    rw [hit] at call
    obtain ⟨u,push,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨le_rfl,fun ok => ⟨ok.nodes,?_,ok.links,ok.grace⟩⟩
    apply slot_update (i := out) (x := u) ok.rows
    rw [Host.pushedAny push]
    exact List.forall_mem_append.mpr ⟨ok.rows _ (List.mem_of_getElem? hit),by simpa using inside ok⟩

theorem link {op} (call : raw.Tree.link a id op n = .ok b)
    (inside : Safe a → Inside a n) : Change a b := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (Vec raw.Link)) a.links.slice id =
      .ok (a.links.val[id.val]?,a.links.slice.set_opt id) := RustM3.update _ _
  simp only [raw.Tree.link,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.links.val[id.val]? with
  | none => simp [hit] at call
  | some v =>
    rw [hit] at call
    obtain ⟨u,push,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨le_rfl,fun ok => ⟨ok.nodes,ok.rows,?_,ok.grace⟩⟩
    apply slot_update (i := id) (x := u) ok.links
    rw [Host.pushedAny push]
    exact List.forall_mem_append.mpr ⟨ok.links _ (List.mem_of_getElem? hit),by simpa using inside ok⟩

open Access.Root

private theorem extended (dst src n) :
    ∀ a i, Returns (Change a) (raw.Tree.extend_loop a dst src n i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Returns (Change a) (loop a i))
  · frame_admissible
  intro loop ih a i b run
  dsimp only at run
  split at run
  · obtain ⟨o,get,run⟩ := returned run
    obtain ⟨mid,step,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    refine Change.trans ?_ (ih mid j b run)
    cases o with
    | none => cases Result.ok_injective step;exact .refl _
    | some => exact put step (fun safe => item safe get)
  cases Result.ok_injective run
  exact .refl _

theorem extend {dst src} (call : raw.Tree.extend a dst src = .ok b) : Change a b := by
  rw [raw.Tree.extend] at call
  obtain ⟨_,_,call⟩ := returned call
  exact extended _ _ _ a _ b call

theorem group {key span} (call : raw.Tree.group a key span = .ok (n,b)) :
    Change a b ∧ Inside b n := by
  rw [raw.Tree.group] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emitted call (fun _ => trivial)
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emitted call (fun _ => trivial)
  obtain ⟨o,_,call⟩ := returned call
  cases o
  · exact emitted call (fun _ => trivial)
  obtain ⟨e,get,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    cases h : e.form <;> simp [h] at copy <;> exact copy.1.symm
  subst f
  cases spread
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact pushed call (read get).2
  exact emitted call (fun _ => trivial)

end RustM4.ParserRoom.Operands
