import Proofs.M4.ExtentFixed

/-! An empty bundle at the end of the table has width zero,
including before allocation. Reserving it cannot change the sum. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open RustM2

theorem next_bundle (call : raw.Tree.bundle a = .ok (out,b)) :
    out.val < b.bundles.val.length := by
  rw [(Blocks.bundle call).2.2.1]
  omega

theorem new_width (call : raw.Tree.bundle a = .ok (out,b)) (i : Nat) :
    width b i = width a i := by
  obtain ⟨step,eq,len,_,read,blank⟩ := Blocks.bundle call
  by_cases lt : i < a.bundles.val.length
  · simp [width,step.previous _ lt]
  by_cases same : i = out.val
  · subst i
    simp [width,read,blank,List.getElem?_eq_none (show a.bundles.val.length ≤ out.val by omega)]
  simp [width,List.getElem?_eq_none (show a.bundles.val.length ≤ i by omega),
    List.getElem?_eq_none (show b.bundles.val.length ≤ i by omega)]

theorem bundle (call : raw.Tree.bundle a = .ok (out,b)) : Pays a b 0 1 := by
  obtain ⟨step,eq,len,_⟩ := Blocks.bundle call
  obtain ⟨nodes,bodies,links⟩ : b.nodes = a.nodes ∧ b.bodies = a.bodies ∧ b.links = a.links := by
    rw [raw.Tree.bundle] at call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,rfl⟩
  have grow : Growth a b := ⟨by rw [nodes],step.bundles,by rw [links]⟩
  intro ks
  refine ⟨grow,?_⟩
  intro k v
  have same : reserve b ks = reserve a ks := Meter.reserve_same fun i _ => new_width call i
  refine ⟨k,⟨v.held.grow step.toGrowth,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro l m
    exact (v.rows l (by rwa [bodies] at m)).trans_le grow.bundles
  · intro e m
    exact grow.indexed (v.terms e (by rwa [nodes] at m))
  · simpa only [new_width call] using v.widths
  · simpa only [links] using v.links
  · rw [same];exact v.pending
  · simpa only [bodies,new_width call,same] using v.opens
  simp only [stock,nodes,bodies]
  omega

theorem scratch (call : raw.Tree.bundle a = .ok (out,b)) :
    Change a ks b (out.val :: ks) 0 0 := by
  obtain ⟨_,eq,_,_,get,blank⟩ := Blocks.bundle call
  have zero : width b out.val = 0 := by simp [width,get,blank]
  have same : reserve b (out.val :: ks) = reserve b ks := by simp [reserve,zero]
  have old : b.bodies = a.bodies := by
    rw [raw.Tree.bundle] at call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  refine ⟨(bundle call ks).toGrowth,?_⟩
  intro k v
  obtain ⟨j,h,more⟩ := (bundle call ks).apply v
  have miss : out.val ∉ ks := fun m => Nat.not_lt_of_ge eq.ge (v.held.2.1 _ m)
  refine ⟨j,⟨⟨List.nodup_cons.mpr ⟨miss,h.held.1⟩,?_,?_⟩,
    h.rows,h.terms,h.widths,h.links,by rw [same];exact h.pending,?_⟩,by omega⟩
  · intro i m
    rcases List.mem_cons.mp m with rfl | hit
    · exact next_bundle call
    exact h.held.2.1 _ hit
  · intro scope mem
    refine ⟨(h.held.2.2 _ mem).1,fun m => ?_⟩
    rcases List.mem_cons.mp m with id | hit
    · rw [old] at mem
      have := (v.held.2.2 scope mem).1
      omega
    exact (h.held.2.2 _ mem).2 hit
  simpa only [same] using h.opens

end RustM4.ParserRoom.Extent
