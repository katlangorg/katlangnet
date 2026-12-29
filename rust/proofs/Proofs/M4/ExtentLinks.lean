import Proofs.M4.ExtentCore

/-! A comparison link consumes one completed operand. It extends
only the addressed chain and proves that the result can refer to it. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open RustM2

variable {id : raw.Chain}

theorem chain (call : raw.Tree.chain a = .ok (id,b)) : Stable a b := by
  rw [raw.Tree.chain] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have grow : Growth a {a with links := v} :=
    ⟨le_rfl,le_rfl,by simp [Host.pushedAny push]⟩
  intro ks
  refine ⟨grow,?_⟩
  intro k ok
  refine ⟨k,⟨ok.held,ok.rows,fun e m => grow.indexed (ok.terms e m),ok.widths,?_,
    ok.pending,ok.opens⟩,le_rfl⟩
  intro v' m
  change v' ∈ v.val at m
  rw [Host.pushedAny push] at m
  rcases List.mem_append.mp m with old | new
  · exact ok.links v' old
  cases List.mem_singleton.mp new
  simp [alloc.vec.Vec.new]

theorem link {op} (call : raw.Tree.link a id op n = .ok b) :
    Pays a b 1 0 ∧ id.val < b.links.val.length := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (Vec raw.Link)) a.links.slice id =
      .ok (a.links.val[id.val]?,a.links.slice.set_opt id) := RustM3.update _ _
  simp only [raw.Tree.link,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.links.val[id.val]? with
  | none => simp [hit] at call
  | some l =>
    rw [hit] at call
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    let dest := {a with links := write a.links id v}
    have grow : Growth a dest := ⟨le_rfl,le_rfl,by simp [dest,write_val]⟩
    refine ⟨?_,(List.getElem?_eq_some_iff.mp hit).choose.trans_le grow.links⟩
    change Pays a dest 1 0
    intro ks
    refine ⟨grow,?_⟩
    intro k ok
    refine ⟨k+1,⟨ok.held,ok.rows,fun e m => grow.indexed (ok.terms e m),?_,?_,
      Nat.le_succ_of_le ok.pending,fun s m => Nat.le_succ_of_le (ok.opens s m)⟩,?_⟩
    · exact fun i => Nat.le_succ_of_le (ok.widths i)
    · apply slot_update (fun xs mx => Nat.le_succ_of_le (ok.links xs mx))
      simpa [Host.pushedAny push] using ok.links _ (List.mem_of_getElem? hit)
    change k + 1 + stock a + 0 ≤ k + stock a + 1
    omega

end RustM4.ParserRoom.Extent
