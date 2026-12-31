import Proofs.M4.SourceBlockedScan
import Proofs.M4.BlockReached
import Proofs.M4.ShellRecords

/-! Incoming visits to the original raw jobs. Distinct scopes may
contain the same text. Count visits by address and keep the two kinds
of address apart. A discarded block wrapper need not be visited. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel ParserRoom SourceImage.Discovery

namespace Incoming

def body : Job → Option Nat
  | .body i => some i.val
  | _ => none

def row : Job → Option Nat
  | .row i => some i.val
  | _ => none

def owners (a : Record) :=
  match a.head with
  | .body _ => a.below.filterMap body
  | _ => []

def blocks (a : Record) :=
  match a.head with
  | .body _ => []
  | _ => a.below.filterMap body

private theorem partition (rs : List Record) :
    ((rs.flatMap Record.below).filterMap body).Perm
      (rs.flatMap blocks ++ rs.flatMap owners) := by
  induction rs with
  | nil => exact .nil
  | cons a rs ih =>
    rw [List.flatMap_cons,List.filterMap_append,List.flatMap_cons,List.flatMap_cons]
    have split : a.below.filterMap body = blocks a ++ owners a := by
      cases h : a.head <;> simp [blocks,owners,h]
    conv_lhs => rw [split]
    exact ((List.Perm.refl _).append ih).trans (exchange ..)

private theorem individual {js : List Job}
    (used : ∀ j ∈ js, body j ≠ none ∨ row j ≠ none)
    (bodies : (js.filterMap body).Nodup) (rows : (js.filterMap row).Nodup) :
    js.Nodup := by
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    obtain ⟨this,more⟩ := List.forall_mem_cons.mp used
    have alone : ∀ f : Job → Option Nat, f j ≠ none → ((j :: js).filterMap f).Nodup → j ∉ js := by
      intro f present once mem
      obtain ⟨v,atJ⟩ := Option.ne_none_iff_exists'.mp present
      rw [List.filterMap_cons,atJ] at once
      exact (List.nodup_cons.mp once).1 (List.mem_filterMap.mpr ⟨j,mem,atJ⟩)
    have tail : ∀ f : Job → Option Nat,
        ((j :: js).filterMap f).Nodup → (js.filterMap f).Nodup := by
      intro f once
      rw [List.filterMap_cons] at once
      cases h : f j <;> rw [h] at once
      · exact once
      exact (List.nodup_cons.mp once).2
    exact List.nodup_cons.mpr ⟨this.elim (fun h => alone body h bodies)
      (fun h => alone row h rows),ih more (tail _ bodies) (tail _ rows)⟩

def claimed (t : raw.Tree) := Blocks.claimed t ++ Shells.cells t

theorem occurrences {t : raw.Tree} {rs : List Record} {b : raw.Body}
    (original : ∀ a ∈ rs, Original t a)
    (once : (rs.map Record.head).Nodup)
    (same : ∀ j, j ∈ rs.map Record.head ↔ j ∈ Job.body b :: rs.flatMap Record.below)
    (decl : (rs.flatMap owners).Nodup ∧ (rs.flatMap owners).Subperm (claimed t))
    (live : (b.val :: rs.flatMap blocks).Nodup)
    (free : List.Disjoint (b.val :: rs.flatMap blocks) (claimed t))
    (rows : ((rs.flatMap Record.below).filterMap row).Nodup) : Occurrences t b := by
  refine ⟨rs,original,?_,once⟩
  have distinct := List.nodup_append.mpr ⟨live,decl.1,
    fun _ x _ y eq => free x (eq.symm ▸ decl.2.subset y)⟩
  have bodies := ((partition rs).cons b.val).nodup_iff.mpr distinct
  have all : (Job.body b :: rs.flatMap Record.below).Nodup := by
    refine individual ?_ (by simpa [body] using bodies) rows
    intro j hit
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp ((same j).mpr hit)
    cases original _ mem <;> simp [body,row]
  exact (List.perm_ext_iff_of_nodup once all).mpr same

end Incoming
end RustM4.SourceAdmission.SourceBranches.Expansion
