import Proofs.M4.ExtentCopy

/-! The one new bundle pays for the receiver. The tail was
allocated before that bundle, and its length was already bounded.
Neither write can touch a pending list or an open destination. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open Blocks (Writes)

theorem single (call : raw.Tree.bundle a = .ok (out,b))
    (add : raw.Tree.put b out n = .ok c) : Stable a c :=
  (bundle call).trans (put add)

theorem single_low (call : raw.Tree.bundle a = .ok (out,b))
    (add : raw.Tree.put b out n = .ok c) : out.val < c.bundles.val.length :=
  (next_bundle call).trans_le (Blocks.put add).bundles

private theorem fresh (make : raw.Tree.bundle a = .ok (out,b))
    (step : Writes b c out.val) (links : c.links = b.links)
    (bound : width c out.val ≤ k + 1) (valid : Valid a ks k) :
    Valid c ks (k+1) := by
  have move := Blocks.temporary make step
  have tables : b.bodies = a.bodies ∧ b.nodes = a.nodes ∧ b.links = a.links := by
    rw [raw.Tree.bundle] at make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    exact ⟨rfl,rfl,rfl⟩
  have sc := step.bodies.trans tables.1
  have nodes := step.nodes.trans tables.2.1
  have ls := links.trans tables.2.2
  have grow : Growth a c := ⟨by rw [nodes],move.bundles,by rw [ls]⟩
  have pending : reserve c ks = reserve a ks :=
    Meter.widths (fun i m => move.previous i (valid.held.2.1 _ m))
  refine ⟨valid.held.grow move.toGrowth,?_,?_,?_,?_,by rw [pending];exact Nat.le_succ_of_le valid.pending,?_⟩
  · intro l m
    exact (valid.rows _ (by rwa [sc] at m)).trans_le grow.bundles
  · intro e m
    exact grow.indexed (valid.terms _ (by rwa [nodes] at m))
  · intro i
    by_cases eq : out.val = i
    · exact eq ▸ bound
    have same : width c i = width b i := by simp [width,step.other i eq]
    rw [same,new_width make]
    exact Nat.le_succ_of_le (valid.widths i)
  · intro v m
    exact Nat.le_succ_of_le (valid.links _ (by rwa [ls] at m))
  intro l m
  rw [sc] at m
  have same : width c l.opens.val = width a l.opens.val := by
    simp [width,move.previous _ (valid.held.2.2 l m).1]
  rw [same,pending]
  exact Nat.le_succ_of_le (valid.opens _ m)

theorem extra {src t} (make : raw.Tree.bundle a = .ok (out,b))
    (add : raw.Tree.put b out n = .ok c) (tail : raw.Tree.extend c out src = .ok t)
    (low : src.val < a.bundles.val.length) : Stable a t := by
  have putAt := Blocks.put add
  have writes := putAt.writes.trans (Blocks.extend tail)
  have old := Blocks.temporary make writes
  obtain ⟨links,amount⟩ := copy tail
  have chain := links.trans (put_tables add).1
  obtain ⟨_,place,_,_,get,blank⟩ := Blocks.bundle make
  have eq : width c src.val = width b src.val := by
    simp [width,putAt.other src.val (by omega)]
  have first : width b out.val = 0 := by simp [width,get,blank]
  rw [eq,Meter.put_width putAt,first,new_width make] at amount
  intro ks
  have more := bundle make ks
  refine ⟨⟨by rw [writes.nodes];exact more.nodes,old.bundles,by rw [chain];exact more.links⟩,?_⟩
  intro k valid
  refine ⟨k+1,fresh make writes chain (amount.trans (by have := valid.widths src.val;omega)) valid,?_⟩
  have size : stock a + 1 ≤ stock t := by
    have grow := writes.size
    have eq := (Blocks.bundle make).2.2.1
    rw [raw.Tree.bundle] at make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    simp only [stock,writes.nodes,writes.bodies] at *
    omega
  omega

end RustM4.ParserRoom.Extent
