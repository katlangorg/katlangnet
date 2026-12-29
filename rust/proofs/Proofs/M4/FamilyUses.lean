import Proofs.M4.FamilyRecords

/-! Publication itself cannot make two edits to a body. Repeated
edits require a repeated arm address, within
one group or across groups. The region offset is immaterial. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

open Lowering

def arms (g : raw.Clauses) := g.branches.val.map (fun c => c.body.val)

def bodies (a : raw.Tree) (i : Nat) := (a.groups.val[i]?).toList.flatMap arms

def assigned (a : raw.Tree) := (published a).flatMap (bodies a)

def allArms (a : raw.Tree) := a.groups.val.flatMap arms

variable {a : raw.Tree} {r : lower.Region}

private theorem writes_one (p : raw.Declaration) :
    writes r a p = ((posted p).flatMap (bodies a)).map (r.bodies.val + ·) := by
  cases p with
  | Clauses id =>
    cases get : a.groups.val[id.val]? <;> simp [writes,posted,get,bodies,arms,targets,Function.comp_def]
  | Property | Assignment => rfl

private theorem writes_in (xs) :
    edits r a xs = ((xs.flatMap posted).flatMap (bodies a)).map (r.bodies.val + ·) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [edits,List.flatMap_cons,writes_one,List.flatMap_cons,List.flatMap_append,List.map_append]
    exact congrArg (_ ++ ·) ih

theorem touched_in (ss) :
    touched r a ss = ((ss.flatMap filed).flatMap (bodies a)).map (r.bodies.val + ·) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [touched,List.flatMap_cons,writes_in,List.flatMap_cons,List.flatMap_append,List.map_append]
    exact congrArg (_ ++ ·) ih

theorem distinct : (touched r a a.bodies.val).Nodup ↔ (assigned a).Nodup := by
  rw [touched_in]
  exact List.nodup_map_iff (fun _ _ h => Nat.add_left_cancel h)

theorem covered {t ids} (ok : Contents t a ids) :
    (published a).Subperm (List.range a.groups.val.length) := by
  apply (List.nodup_append.mp ok.distinct).2.1.subperm
  intro i mem
  obtain ⟨_,_,_,hit,_⟩ := ok.complete i mem
  exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).choose

theorem arm_pool {t ids} (ok : Contents t a ids) : (assigned a).Subperm (allArms a) := by
  have eq : (List.range a.groups.val.length).flatMap (bodies a) = allArms a := by
    have read : (List.range a.groups.val.length).map (bodies a) =
        a.groups.val.map arms := by
      apply List.ext_getElem
      · simp
      intro i hi _
      have bound : i < a.groups.val.length := by simpa using hi
      simp [bodies,List.getElem?_eq_getElem bound]
    exact congrArg List.flatten read
  obtain ⟨ys,perm,part⟩ := covered ok
  rw [←eq]
  exact ⟨_,perm.flatMap_right _,part.flatMap _⟩

end RustM4.ParserRoom.Registry
