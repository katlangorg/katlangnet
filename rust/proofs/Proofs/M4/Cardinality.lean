import Relations.M4.Cardinality
import Proofs.M4.Iteration
import Proofs.Count

/-! The same decision serves lifting, checks on open targets and the
root gate. It is total for every register of patterns in the arena,
including malformed levels and collecting-only declarations. -/

namespace RustM4.Cardinality

open Aeneas.Std katlang_kernel RustM2

theorem classify (p : graph.Pattern) :
    signature.shapes.collecting p = .ok (KatLang.NeedPattern.isCollecting (head p)) := by
  cases h : p.kind with
  | Bind b => cases e : b.mode <;> simp [signature.shapes.collecting,h,e,head,KatLang.NeedPattern.isCollecting]
  | _ => simp [signature.shapes.collecting,h,head,KatLang.NeedPattern.isCollecting]

private theorem zero (ps : List KatLang.NeedPattern) :
    KatLang.needAcceptsCardinality ps 0 =
      decide (KatLang.needMinimumSuppliedSlots ps = 0) := by
  cases q : ps.findIdx? KatLang.NeedPattern.isCollecting with
  | none =>
    rw [RustBinder.fixed_gate q]
    apply Bool.eq_iff_iff.mpr
    simp [KatLang.needMinimumSuppliedSlots, RustBinder.none_fixed q]
  | some i =>
    rw [RustBinder.collecting_gate q]
    simp

theorem requires (g : graph.Graph) (id : graph.Patterns) (xs : Vec graph.Pattern)
    (h : g.patterns.val[id.val]? = some xs) :
    signature.shapes.requires g id = .ok (required xs.val) := by
  have slice : (alloc.vec.Vec.deref xs).val = xs.val := Slice.from_val _ _
  have access : graph.Graph.items g id = .ok (alloc.vec.Vec.deref xs) := by
    have d : (alloc.vec.Vec.deref g.patterns).val = g.patterns.val := Slice.from_val _ _
    simp [graph.Graph.items,fetch,d,h]
  have single (p : graph.Pattern) :
      required [p] = !(KatLang.NeedPattern.isCollecting (head p)) := by
    cases h : p.kind with
    | Bind b => cases c : b.mode <;> simp only [required,List.map_cons,List.map_nil,head,h,c] <;> rfl
    | _ => simp only [required,List.map_cons,List.map_nil,head,h]; rfl
  have multiple (p q : graph.Pattern) (ps : List graph.Pattern) : required (p::q::ps) = true := by
    unfold required
    split
    · rename_i valid
      rw [zero]
      have positive : KatLang.needMinimumSuppliedSlots ((p::q::ps).map head) ≠ 0 := by
        unfold RustBinder.Valid at valid
        unfold KatLang.needMinimumSuppliedSlots
        rw [List.length_map,List.length_cons,List.length_cons]
        omega
      simpa using positive
    rfl
  rw [signature.shapes.requires,access,bind_ok]
  cases eq : xs.val with
  | nil => simp [slice,eq,core.slice.Slice.is_empty,Slice.length];rfl
  | cons p ps =>
    cases ps with
    | nil => simp [slice,eq,fetch,classify,single]
    | cons q qs =>
      simp [slice,eq,multiple,core.slice.Slice.is_empty,Slice.length]

theorem empty : required [] = false := by rfl

theorem collecting (p : graph.Pattern) (b : graph.Capture)
    (h : p.kind = .Bind b) (mode : b.mode = .Collecting) :
    required [p] = false := by
  simp only [required,head,List.map_cons,List.map_nil,h,mode]
  rfl

end RustM4.Cardinality
