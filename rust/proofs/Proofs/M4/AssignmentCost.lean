import Proofs.M4.ParserRecords

/-! Initial assignment storage. Charge each written target to the
length of its own pattern vector. A single vector may hold many
targets, including repeated names and repaired collectors. -/

namespace RustM4.ParserRoom.Targets

open Aeneas.Std katlang_kernel RustM3 parser

def slot : raw.Declaration → List Nat
  | .Assignment _ _ i _ => [i.val]
  | _ => []

def inScope (s : raw.Scope) : List Nat := s.declarations.val.flatMap slot

def written (a : raw.Tree) := a.bodies.val.flatMap inScope

def declarations (a : raw.Tree) := (a.bodies.val.flatMap (·.declarations.val)).length

def width (a : raw.Tree) (i : Nat) :=
  match a.patterns.val[i]? with
  | none => 0
  | some v => v.val.length

def assigned (a : raw.Tree) := ((written a).map (width a)).sum

open Lowering

private theorem bill (a : raw.Tree) (xs : List raw.Declaration) :
    demand a xs = xs.length + 3 * (xs.flatMap slot).length +
      12 * ((xs.flatMap slot).map (width a)).sum := by
  induction xs with
  | nil => simp [demand]
  | cons x xs ih =>
    simp only [demand,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases x with
    | Assignment _ _ id _ =>
      cases h : a.patterns.val[id.val]? <;> simp [cost,slot,width,h] <;> omega
    | Property | Clauses => simp [slot,cost];omega

private theorem total_cost (a : raw.Tree) (ss : List raw.Scope) :
    total a ss = (ss.flatMap (·.declarations.val)).length + 3 * (ss.flatMap inScope).length +
      12 * ((ss.flatMap inScope).map (width a)).sum := by
  induction ss with
  | nil => simp [total]
  | cons s ss ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,bill]
    simp only [List.flatMap_cons,List.length_append,List.map_append,List.sum_append,inScope]
    omega

theorem assignment_cost (a : raw.Tree) : total a a.bodies.val =
    declarations a + 3 * (written a).length + 12 * assigned a := total_cost a _

private theorem slice_sum {a : raw.Tree} {xs : List Nat}
    (unique : xs.Nodup) (valid : ∀ i ∈ xs, i < a.patterns.val.length) :
    (xs.map (width a)).sum ≤ (a.patterns.val.map fun v => v.val.length).sum := by
  have sub : xs.Subperm (List.range a.patterns.val.length) :=
    unique.subperm (fun {i} mem => List.mem_range.mpr (valid i mem))
  have all : (List.range a.patterns.val.length).map (width a) =
      a.patterns.val.map (fun v => v.val.length) := by
    apply List.ext_getElem
    · simp
    intro i hi _
    have bound : i < a.patterns.val.length := by simpa using hi
    simp [width,List.getElem?_eq_getElem bound]
  rw [←all]
  obtain ⟨ys,perm,part⟩ := sub
  rw [←(perm.map (width a)).sum_eq]
  have sub_sum {ps qs : List Nat} (h : ps.Sublist qs) : ps.sum ≤ qs.sum := by
    induction h with
    | slnil => exact Nat.le_refl _
    | cons | cons_cons => simp only [List.sum_cons] at *;omega
  exact sub_sum (part.map _)

theorem allowance {d : raw.Document}
    (unique : (written d.tree).Nodup)
    (valid : ∀ i ∈ written d.tree, i < d.tree.patterns.val.length) :
    allocationCount d ≤ TablesUsed d.tree + 13 * headCount d + 4 * declarations d.tree := by
  have single : ∀ ss : List raw.Scope,
      (ss.flatMap inScope).length ≤ (ss.flatMap (·.declarations.val)).length := by
    intro ss
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have one : ∀ ds : List raw.Declaration, (ds.flatMap slot).length ≤ ds.length := by
        intro ds
        induction ds with
        | nil => simp
        | cons x ds prev => cases x <;>
            simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,slot] <;> omega
      simp only [List.flatMap_cons,List.length_append]
      exact Nat.add_le_add (one _) ih
  have members : (written d.tree).length ≤ declarations d.tree := single _
  have amount : assigned d.tree ≤ headCount d := slice_sum unique valid
  unfold allocationCount TablesUsed
  rw [assignment_cost]
  omega

end RustM4.ParserRoom.Targets
