import Proofs.Driver.ReadLevels
import Proofs.Driver.Repairs
import Proofs.Driver.ScopeBudget
import Proofs.Driver.NewNames

/-! Every list of one written head is processed once before a family decision. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {w : SourceFile} {t u : raw.Tree} {v z : Reader}

variable {ps : List Pat} {data : List (List Pat)} {x : Pat}

variable {ns : List Word} {h : Head} {start direct nested outer : Bool} {idx : Usize}

def levelsCost (data : List (List Pat)) := data.length + outlay data.flatten

def collectorsFixed (data : List (List Pat)) := data.map (repair false false)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4096 in
theorem checkLevels (lists : Levels t idx.val data)
    (last : t.patterns.val.length = idx.val + data.length)
    (before : h.root.val ≤ idx.val) (flag : outer = decide (idx = h.root))
    (ok : Examined w.s start direct nested ps h)
    (usable : ∀ x ∈ (collectorsFixed data).flatten, guardAt w 0 w.text.val.length x)
    (complete : ns = classOf w.s (ps ++ (collectorsFixed data).flatten))
    (space : FitsHead h ps (levelsCost (collectorsFixed data))) :
    ∃ h' u, Parser.signature_loop0 t w.initial.numbers w.text h idx =
        .ok (u.nodes,u.bundles,u.links,u.bodies,u.patterns,u.groups,h') ∧
      Swept t idx.val u ∧ Levels u idx.val (collectorsFixed data) ∧
      ExaminedLevels w.s ns start direct nested outer ps h (idx.val-h.root.val) (collectorsFixed data) h' ∧
      h'.excess = (h.excess || data.any tooMany) := by
  induction data generalizing h t idx outer direct nested ps with
  | nil =>
    have done : ¬idx < alloc.vec.Vec.len t.patterns := by simp [UScalar.lt_equiv,last]
    refine ⟨h,t,?_,.refl _ _,.nil _ _,doneLevels ok,by simp⟩
    rw [Parser.signature_loop0,ite_eq_right done]
  | cons row more ih =>
    let rows := collectorsFixed more
    let current := repair false false row
    have eq : collectorsFixed (row :: more) = current :: rows := rfl
    rw [eq,List.flatten_cons] at usable complete
    rw [eq] at space ⊢
    obtain ⟨v,get,read,tail⟩ := lists.split
    have fit : levelsCost (current::rows) = 1+outlay current+levelsCost rows := by
      rw [levelsCost,levelsCost,List.length_cons,List.flatten_cons,outlay_append];omega
    rw [fit] at space
    obtain ⟨q,u,vs,level,patch,place,newCells,fact,marked,rest⟩ :=
      readLevel read get before flag ok (fun x mem => usable x (List.mem_append_left _ mem))
        complete space
    have at' : idx.val < t.patterns.val.length := (List.getElem?_eq_some_iff.mp get).choose
    have lt : idx < alloc.vec.Vec.len t.patterns := by simpa [UScalar.lt_equiv] using at'
    have succ := Layout.inc_val idx (lt_of_lt_of_le at' t.patterns.property)
    have usable' : ∀ x ∈ (collectorsFixed more).flatten, guardAt w 0 w.text.val.length x :=
      fun x mem => usable x (List.mem_append_right _ mem)
    have before' : q.root.val < (Layout.inc idx).val := by rw [fact.root,succ];omega
    obtain ⟨result,z,over,sweep,known,summary,bad⟩ := ih
      (idx := Layout.inc idx) (by rw [succ];exact patch.later tail)
      (by rw [patch.height,succ,last,List.length_cons];omega)
      before'.le (outer := false) (by simp [ne_of_gt before']) fact.fact usable'
      (by rw [List.append_assoc];exact complete) rest
    rw [succ] at sweep known
    refine ⟨result,z,?_,Swept.next patch sweep,Levels.cons (sweep.before place (by omega)) newCells known,?_,?_⟩
    · rw [Parser.signature_loop0,ite_eq_left lt]
      simp only [level,lift,bind_ok]
      exact over
    · rw [show (Layout.inc idx).val-q.root.val = idx.val-h.root.val+1 by
        rw [succ,fact.root];omega] at summary
      exact joinLevels fact summary
    rw [bad,marked,List.any_cons,Bool.or_assoc]

end

/-! When every list has room for its collectors, the entire written head survives. -/

section

variable {ps : List Pat} {x : Pat}

mutual
  theorem preserveChild (x : Pat) (seen : Bool)
      (cap : (seen && matchesCollect x) = false) (inner : (sublevels x).any tooMany = false) :
      repairedItem false seen x = x := by
    cases x with
    | list children _ | seq children _ =>
      simp only [sublevels,List.any_cons,Bool.or_eq_false_iff,tooMany,decide_eq_false_iff_not] at inner
      simp only [repairedItem,preserveRows children false (by simp;omega) inner.2]
    | bind id k => cases k <;> cases seen <;> first | rfl | contradiction
    | _ => rfl
  theorem preserveRows (ps : List Pat) (seen : Bool)
      (cap : ps.countP matchesCollect + seen.toNat ≤ 1) (inner : (restLevels ps).any tooMany = false) :
      repair false seen ps = ps := by
    cases ps with
    | nil => rfl
    | cons x xs =>
      simp only [restLevels,List.any_append,Bool.or_eq_false_iff] at inner
      have blocked : (seen && matchesCollect x) = false := by
        cases seen <;> cases hm : matchesCollect x <;> simp [hm] at cap ⊢
      have small : xs.countP matchesCollect + (seen || matchesCollect x).toNat ≤ 1 := by
        cases seen <;> cases hm : matchesCollect x <;> simp [hm] at cap ⊢ <;> omega
      simp only [repair,preserveChild x seen blocked inner.1,
        preserveRows xs (seen || matchesCollect x) small inner.2]
end

theorem untouchedCollector (h : excess ps = false) : repair false false ps = ps := by
  simp only [excessive,List.any_cons,Bool.or_eq_false_iff,tooMany,decide_eq_false_iff_not] at h
  exact preserveRows ps false (by simp;omega) h.2

theorem noChildren (h : ps.all fixed = true) : restLevels ps = [] := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [restLevels,ih h.2,List.append_nil]
    have := h.1
    cases x <;> first | rfl | contradiction

theorem catchesTop (s : Source) (ps : List Pat) :
    let rows := (ps :: restLevels ps).flatten
    (!ps.isEmpty && rows.all fixed && decide (immediateNames s rows).Nodup) = catchAll s ps := by
  by_cases h : ps.all fixed = true
  · simp [noChildren h,catchAll]
  simp [catchAll,List.flatten_cons,h]

end

/-! Recovery does not alter source extents, numeric references or the order of occurrences. -/

section

variable {w : SourceFile} {r : Mask} {a : Point}

variable {ps qs : List Pat} {x : Pat} {i j : Nat}

def Locations (x y : Pat) :=
  patternName x = patternName y ∧
  ∀ (w : SourceFile) (i j : Nat), guardAt w i j x → guardAt w i j y

theorem samePlace (r seen : Bool) (x : Pat) : Locations x (repairedItem r seen x) := by
  cases x with
  | bind loc k => cases k <;> exact ⟨rfl,fun _ _ _ a => a⟩
  | _ => exact ⟨rfl,fun _ _ _ a => a⟩

mutual
  theorem childPlace (r seen : Bool) (x : Pat) :
      List.Forall₂ Locations (descendants x) (descendants (repairedItem r seen x)) := by
    cases x with
    | list children _ | seq children _ => exact repairPlace r false children
    | bind id k => cases k <;> exact .nil
    | _ => exact .nil
  theorem repairPlace (r seen : Bool) (ps : List Pat) :
      List.Forall₂ Locations (flattened ps) (flattened (repair r seen ps)) := by
    cases ps with
    | nil => exact .nil
    | cons x xs =>
      rw [repair,flattened,flattened]
      exact .cons (samePlace r seen x) (Depth.concatenate (childPlace r seen x)
        (repairPlace r (seen || matchesCollect x) xs))
end

theorem Trail.repair (h : Trail w i j ps) (eq : List.Forall₂ Locations ps qs) :
    Trail w i j qs := by
  induction h generalizing qs with
  | nil low => cases eq;exact .nil low
  | cons low valid _ ih =>
    cases eq with
    | cons place rest => exact .cons low (place.2 _ _ _ valid) (ih rest)

theorem repairFlatLength (r seen : Bool) (ps : List Pat) :
    (flattened (repair r seen ps)).length = (flattened ps).length :=
  (repairPlace r seen ps).length_eq.symm

theorem sameNameSites (eq : List.Forall₂ Locations ps qs) :
    ps.filterMap patternName = qs.filterMap patternName := by
  induction eq with
  | nil => rfl
  | cons place _ ih => rw [List.filterMap_cons,List.filterMap_cons,place.1,ih]

end

/-! Collector recovery preserves all meta names and their multiplicities. -/

section

variable {w : SourceFile} {r : Mask} {a : Point}

variable {ps qs : List Pat} {x : Pat}

theorem anyOrder (a : ps.Perm qs) (test : Pat → Bool) : ps.any test = qs.any test := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true,a.mem_iff]

theorem allOrder (a : ps.Perm qs) (test : Pat → Bool) : ps.all test = qs.all test := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true,a.mem_iff]

theorem rowsMeta (r : Bool) (rows : List (List Pat)) :
    (rows.map (repair r false)).flatten.any metaBinder = (!r && rows.flatten.any metaBinder) := by
  induction rows with
  | nil => simp
  | cons row more ih =>
    rw [List.map_cons,List.flatten_cons,List.any_append,levelMeta,ih,List.flatten_cons,List.any_append]
    cases r <;> simp

theorem repairedMeta (r : Bool) (ps : List Pat) :
    (flattened (repair r false ps)).any metaBinder = (!r && (flattened ps).any metaBinder) := by
  rw [←anyOrder (orderVisit _),←anyOrder (orderVisit ps),restRepair,←List.map_cons,rowsMeta]

theorem nestedMeta (ps : List Pat) :
    (restLevels (repair false false ps)).flatten.any metaBinder =
      (ps.flatMap descendants).any metaBinder := by
  rw [restRepair,rowsMeta,anyOrder (insideVisit ps)]
  rfl

def SameMark (x y : Pat) := patternName x = patternName y ∧ metaBinder x = metaBinder y

mutual
  theorem markChild (x : Pat) (a : Bool) :
      List.Forall₂ SameMark (descendants x) (descendants (repairedItem false a x)) := by
    cases x with
    | seq cs _ | list cs _ => exact markRows cs false
    | bind id k => cases k <;> exact .nil
    | _ => exact .nil
  theorem markRows (ps : List Pat) (a : Bool) :
      List.Forall₂ SameMark (flattened ps) (flattened (repair false a ps)) := by
    cases ps with
    | nil => exact .nil
    | cons x xs =>
      rw [repair,flattened,flattened]
      exact .cons ⟨(samePlace _ _ _).1,by rw [singleMeta];rfl⟩
        (Depth.concatenate (markChild x a) (markRows xs (a || matchesCollect x)))
end

theorem repeatedMeta (names : List Word) (both : List.Forall₂ SameMark ps qs) :
    let test := fun x => metaBinder x &&
      (patternName x).any (fun loc => decide (1 < names.count (w.s.spelling loc)))
    qs.any test = ps.any test := by
  dsimp only
  induction both with
  | nil => rfl
  | cons eq _ ih => rw [List.any_cons,List.any_cons,eq.1,eq.2,ih]

theorem sameMetaName (w : SourceFile) (ps : List Pat) :
    repeated w.s (repair false false ps) metaBinder = repeated w.s ps metaBinder := by
  unfold repeated Grammar.allNames immediateNames
  rw [←sameNameSites (repairPlace false false ps)]
  exact repeatedMeta (w := w) _ (markRows ps false)

end

end RustM3.Driver
