import Proofs.M4.MeterGrowth

/-! Appending a single row can increase the reserve for at most
one pending list. A known private destination has no such charge. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Blocks (Put)
open RustM2

variable {keys : List Nat}

private theorem put_sizes (call : raw.Tree.put a out n = .ok b) :
    cells b = cells a ∧ footprint b = footprint a := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec raw.Node)) a.bundles.slice out =
      .ok (a.bundles.val[out.val]?,a.bundles.slice.set_opt out) := RustM3.update _ _
  simp only [raw.Tree.put,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bundles.val[out.val]? with
  | none => simp [hit] at call
  | some v =>
    rw [hit] at call
    obtain ⟨u,_,call⟩ := returned call
    cases Result.ok_injective call
    change cells {a with bundles := write a.bundles out u} = cells a ∧
      footprint {a with bundles := write a.bundles out u} = footprint a
    simp [footprint,cells,TablesUsed,write_val]

theorem put_cells (call : raw.Tree.put a out n = .ok b) : cells b = cells a :=
  (put_sizes call).1

theorem put_valid (step : Put a b i n) (ok : Valid a keys) : Valid b keys :=
  ⟨ok.ranked.same step.nodes_eq,ok.guarded.grow step.toGrowth⟩

theorem put_width (step : Put a b i n) : width b i = width a i + 1 := by
  obtain ⟨v,u,prev,post,add⟩ := step.position
  simp [width,prev,post,add]

theorem unchanged (step : Put a b i n) (miss : i ∉ keys) :
    reserve b keys = reserve a keys :=
  widths fun k mem => step.other k fun h => miss (h.symm ▸ mem)

theorem limited (step : Put a b i n) (nd : keys.Nodup) :
    reserve b keys ≤ reserve a keys + 1 := by
  induction keys with
  | nil => simp [reserve]
  | cons k ks ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    change width b k + reserve b ks ≤ width a k + reserve a ks + 1
    by_cases eq : i = k
    · subst k
      rw [put_width step,unchanged step miss]
      omega
    have same : width b k = width a k := by simp [width,step.other _ eq]
    have := ih tail
    omega

theorem put (call : raw.Tree.put a out n = .ok b) : Spent a b 256 := by
  intro keys valid
  have step := Blocks.put call
  refine ⟨put_valid step valid,?_⟩
  have bound := limited step valid.guarded.1
  unfold load
  rw [(put_sizes call).2]
  omega

theorem private_put (call : raw.Tree.put a out n = .ok b) (miss : out.val ∉ keys) :
    Pays a keys b keys 0 := by
  intro valid
  have step := Blocks.put call
  exact settled (put_valid step valid) (put_sizes call).2.le (unchanged step miss)

end RustM4.ParserRoom.Meter
