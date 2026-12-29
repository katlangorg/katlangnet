import Proofs.M4.ExtentCore

/-! A write to a scratch bundle and a write to an open
destination are mutually exclusive. In either case one unit
covers all width inequalities, even if the input had errors. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open Blocks (Put)
open RustM2

theorem put_tables (call : raw.Tree.put a out n = .ok b) :
    b.links = a.links ∧ b.bundles.val.length = a.bundles.val.length := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (Vec raw.Node)) a.bundles.slice out =
      .ok (a.bundles.val[out.val]?,a.bundles.slice.set_opt out) := RustM3.update _ _
  simp only [raw.Tree.put,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bundles.val[out.val]? with
  | none => simp [hit] at call
  | some v =>
    rw [hit] at call
    obtain ⟨u,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,show (write a.bundles out u).val.length = _ by simp [write_val]⟩

theorem written (step : Put a b i n) : width b j ≤ width a j + 1 := by
  by_cases eq : i = j
  · subst j;exact (Meter.put_width step).le
  simp [width,step.other _ eq]

theorem put (call : raw.Tree.put a out n = .ok b) : Pays a b 1 0 := by
  obtain ⟨links,len⟩ := put_tables call
  have step := Blocks.put call
  have grow : Growth a b := ⟨by rw [step.nodes_eq],step.bundles,by rw [links]⟩
  intro ks
  refine ⟨grow,?_⟩
  intro k ok
  have bound := Meter.limited step ok.held.1
  have pending := ok.pending
  refine ⟨k+1,⟨ok.held.grow step.toGrowth,?_,?_,?_,?_,by omega,?_⟩,?_⟩
  · simpa only [step.unaltered,len] using ok.rows
  · intro e m
    exact grow.indexed (ok.terms _ (by rwa [step.nodes_eq] at m))
  · intro i
    exact (written step).trans (Nat.succ_le_succ (ok.widths i))
  · intro v m
    exact Nat.le_succ_of_le (ok.links _ (by rwa [links] at m))
  · intro h mem
    rw [step.unaltered] at mem
    have old := ok.opens h mem
    by_cases same : out.val = h.opens.val
    · have miss : out.val ∉ ks := by rw [same];exact (ok.held.2.2 _ mem).2
      rw [Meter.unchanged step miss]
      have := written (j := h.opens.val) step
      omega
    have eq : width b h.opens.val = width a h.opens.val := by simp [width,step.other _ same]
    omega
  simp only [stock,step.nodes_eq,step.unaltered,len]
  omega

end RustM4.ParserRoom.Extent
