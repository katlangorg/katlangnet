import Proofs.M4.ExtentReserve

/-! An open-copy iteration puts exactly one item at the
destination. The source index advances without saturation because
the item read succeeded. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open RustM2

variable {src : raw.Bundle} {idx next : Usize}

theorem advance {m : raw.Node} (read : raw.Tree.item a src idx = .ok (some m))
    (inc : lift (core.num.Usize.saturating_add idx 1#usize) = .ok next) :
    idx.val < width a src.val ∧ next.val = idx.val + 1 := by
  cases Result.ok_injective inc
  simp only [raw.Tree.item,fetch,deref_val,bind_ok] at read
  cases h : a.bundles.val[src.val]? with
  | none => simp [h] at read
  | some items =>
    rw [h] at read
    have low : idx.val < items.val.length := by
      cases item : items.val[idx.val]? with
      | none => simp [item] at read
      | some => exact (List.getElem?_eq_some_iff.mp item).choose
    refine ⟨by simpa [width,h] using low,?_⟩
    rw [Structural.saturated]
    exact Nat.min_eq_right (low.trans_le items.property)

theorem Room.copy (h : Room a s src idx) (low : idx.val < width a src.val)
    (inc : next.val = idx.val + 1) (push : raw.Tree.put a out n = .ok b)
    (diff : out.val ≠ src.val) (dest : ∃ t ∈ a.bodies.val, t.opens = out) :
    Room b s src next := by
  obtain ⟨xs,prior,t,slots,k,v,cap,room⟩ := h
  obtain ⟨scope,m,rfl⟩ := dest
  have step := Blocks.put push
  obtain ⟨links,len⟩ := put_tables push
  have grow : Growth a b := ⟨by rw [step.nodes_eq],step.bundles,by rw [links]⟩
  have same := Meter.unchanged step (v.held.2.2 scope m).2
  have shorter : width b src.val = width a src.val := by simp [width,step.other _ diff]
  have budget : ∀ l ∈ b.bodies.val, width b l.opens.val + reserve b (keys xs) +
      (width b src.val - next.val) ≤ k := by
    intro l mem
    rw [step.unaltered] at mem
    have := room _ mem
    have change := written (j := l.opens.val) step
    omega
  refine ⟨xs,prior,t,fun x mem => grow.slot (slots _ mem),k,
    ⟨v.held.grow step.toGrowth,?_,?_,?_,?_,?_,?_⟩,?_,budget⟩
  · simpa only [step.unaltered,len] using v.rows
  · intro e mem
    exact grow.indexed (v.terms _ (by rwa [step.nodes_eq] at mem))
  · intro i
    by_cases eq : scope.opens.val = i
    · subst i
      have := budget scope (by rw [step.unaltered];exact m)
      omega
    simpa only [width,step.other i eq] using v.widths i
  · simpa only [links] using v.links
  · rw [same];exact v.pending
  · intro l mem
    have := budget l mem
    omega
  simpa only [stock,step.nodes_eq,len,step.unaltered] using cap

end RustM4.ParserRoom.Extent
