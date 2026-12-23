import Proofs.Driver.PatternScope

/-! Accounting for retained declarations and delayed family checks. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {a : Point}

variable {ps : List Pat}

variable {ds : List Syntax.Declaration} {arms : List Syntax.Arm} {g : Group}

def armCost (a : Syntax.Arm) :=
  6 + pieces (Grammar.armHead a).parameters + scopeAmount (Grammar.armBody a)

def armUnits (a : Syntax.Arm) := 6 + armCost a

def groupUnits (g : Group) := (g.arms.map armUnits).sum

def declUnits (d : Syntax.Declaration) : Nat :=
  match d with
  | .single _ body .. => 2 + scopeAmount body
  | .assignment _ _ ps body => 2 + ps.length + scopeAmount body
  | .clauses _ a rest => ((a::rest).map armCost).sum

def declaredUnits (ds : List Syntax.Declaration) := (ds.map declUnits).sum

def familyUnits (gs : List Group) := (gs.map groupUnits).sum

def unitsFor (items : Items) := amounts items.opens + amounts items.rows +
    declaredUnits items.declarations + familyUnits items.groups

theorem armUnits_min (a : Syntax.Arm) : 12 ≤ armUnits a := by
  unfold armUnits armCost;omega

theorem clauseCount (arms : List Syntax.Arm) :
    12*arms.length ≤ (arms.map armUnits).sum := by
  induction arms with
  | nil => simp
  | cons a xs ih =>
    have := armUnits_min a
    simp only [List.length_cons,List.map_cons,List.sum_cons];omega

theorem groupUnits_min (g : Group) : 12 ≤ groupUnits g := by
  have := clauseCount g.arms
  simp only [Group.arms,List.length_cons] at this
  unfold groupUnits Group.arms
  omega

theorem declaredCount (ds : List Syntax.Declaration) :
    ds.length ≤ declaredUnits ds := by
  induction ds with
  | nil => exact Nat.zero_le _
  | cons d more ih =>
    have small : 1 ≤ declUnits d := by
      cases d with
      | clauses _ a rest =>
        simp only [declUnits,List.map_cons,List.sum_cons,armCost];omega
      | _ => simp only [declUnits];omega
    unfold declaredUnits at *
    rw [List.length_cons,List.map_cons,List.sum_cons];omega

theorem familyCount (gs : List Group) : 12*gs.length ≤ familyUnits gs := by
  induction gs with
  | nil => simp [familyUnits]
  | cons a xs ih =>
    have := groupUnits_min a
    unfold familyUnits at *
    simp only [List.length_cons,List.map_cons,List.sum_cons];omega

theorem declaredMore (ds : List Syntax.Declaration) (d : Syntax.Declaration) :
    declaredUnits (ds++[d]) = declaredUnits ds + declUnits d := by
  simp [declaredUnits]

theorem familyMore (gs : List Group) (g : Group) :
    familyUnits (gs++[g]) = familyUnits gs + groupUnits g := by
  simp [familyUnits]

theorem groupLarger (g : Group) (a : Syntax.Arm) :
    groupUnits {g with rest := g.rest ++ [a]} = groupUnits g + armUnits a := by
  simp [groupUnits,Group.arms,Nat.add_assoc]

theorem groupReleased (g : Group) :
    groupUnits g = 6*g.arms.length + declUnits g.declaration := by
  have eq (arms : List Syntax.Arm) :
      (arms.map armUnits).sum = 6*arms.length + (arms.map armCost).sum := by
    induction arms with
    | nil => simp
    | cons a xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,ih,armUnits];omega
  exact eq g.arms

end

/-! Level-order processing permutes the source occurrences without duplicating any pattern. -/

section

variable {ps : List Pat} {x : Pat}

mutual
  theorem childVisit (x : Pat) :
      (sublevels x).flatten.Perm (descendants x) := by
    cases x with
    | list children _ | seq children _ => exact orderVisit children
    | _ => exact .nil
  theorem insideVisit (ps : List Pat) :
      (restLevels ps).flatten.Perm (ps.flatMap descendants) := by
    cases ps with
    | nil => exact .nil
    | cons x xs =>
      simp only [restLevels,List.flatten_append,List.flatMap_cons]
      exact (childVisit x).append (insideVisit xs)
  theorem orderVisit (ps : List Pat) :
      (ps::restLevels ps).flatten.Perm (flattened ps) := by
    cases ps with
    | nil => exact .nil
    | cons x xs =>
      simp only [List.flatten_cons,restLevels,List.flatten_append,List.cons_append,
        flattened]
      apply List.Perm.cons
      refine List.Perm.trans ?_ ((childVisit x).append (orderVisit xs))
      simpa only [List.flatten_cons,List.append_assoc] using
        (List.perm_append_comm (l₁ := xs) (l₂ := (sublevels x).flatten)).append_right
          (restLevels xs).flatten
end

mutual
  theorem sublevelCount (x : Pat) :
      (sublevels x).length ≤ (descendants x).length+1 := by
    cases x with
    | list children _ | seq children _ => exact Nat.succ_le_succ (levelCount children)
    | _ => exact Nat.zero_le _
  theorem levelCount (ps : List Pat) :
      (restLevels ps).length ≤ (flattened ps).length := by
    cases ps with
    | nil => exact le_rfl
    | cons x xs =>
      have := sublevelCount x
      have := levelCount xs
      simp only [restLevels,flattened,List.length_append,List.length_cons]
      omega
end

end

/-! The final structural census fits the charge reserved while the rows were parsed. -/

section

variable {a : Point}

variable {ps : List Pat} {x : Pat}

theorem nestedUnits (ps : List Pat) :
    bulk (Grammar.nested ps) = (restLevels ps).length := by
  cases ps with
  | nil => simp only [Grammar.nested,restLevels,List.length_nil,bulk_nil]
  | cons x xs =>
    rw [restLevels,List.length_append]
    cases x with
    | list children _ | seq children _ =>
      rw [Grammar.nested,bulk_cons,parameters,branch,join_mass,nestedUnits children,
        nestedUnits xs,sublevels,List.length_cons,Nat.add_comm 1]
    | _ =>
      simp only [Grammar.nested,nestedUnits xs,sublevels,List.length_nil,Nat.zero_add]

theorem paramsUnits (ps : List Pat) :
    mass (parameters ps) ≤ 1 + pieces ps := by
  rw [parameters,branch,join_mass,nestedUnits,pieces]
  have := levelCount ps
  omega

theorem branchesUnits (arms : List Syntax.Arm) :
    bulk (alternatives arms) ≤ (arms.map armCost).sum := by
  induction arms with
  | nil => exact bulk_nil.le
  | cons a xs ih =>
    obtain ⟨h,s⟩ := a
    have := paramsUnits h.parameters
    simp only [alternatives,bulk_cons,bulk_nil,branch,join_mass,List.map_cons,List.sum_cons,
      armCost,Grammar.armHead,Grammar.armBody,scopeAmount]
    omega

theorem declarationUnits (ds : List Syntax.Declaration) :
    bulk (Grammar.declarations ds) ≤ declaredUnits ds := by
  unfold declaredUnits
  induction ds with
  | nil => exact bulk_nil.le
  | cons d more ih =>
    rw [List.map_cons,List.sum_cons]
    cases d with
    | single | assignment =>
      simp only [Grammar.declarations,bulk_cons,bulk_nil,branch,join_mass,declUnits,scopeAmount]
      omega
    | clauses g a rest =>
      obtain ⟨h,s⟩ := a
      have := paramsUnits h.parameters
      have all := branchesUnits rest
      rw [Grammar.declarations]
      cases g.kind <;>
        simp only [bulk_cons,bulk_nil,bulk_append,branch,join_mass,declUnits,List.map_cons,
          List.sum_cons,armCost,Grammar.armHead,Grammar.armBody,scopeAmount] <;> omega

theorem finishedScopeCharge (os rows : List Term) (ds : List Syntax.Declaration) (block : Bool) :
    scopeAmount (.mk os ds rows block) ≤ amounts os + amounts rows + declaredUnits ds := by
  simp only [scopeAmount,contents,bulk_append,amounts]
  have := declarationUnits ds
  omega

end

end RustM3.Driver
