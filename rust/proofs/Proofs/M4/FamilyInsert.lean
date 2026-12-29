import Proofs.M4.FamilyContents

/-! On publishing a group the corresponding permission is consumed.
New property spellings come directly from the token tape. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

variable {t : Units} {a b : raw.Tree} {ts us : Directory}
  {xs : List Action} {x : Action} {s u : Stack} {ids : List Nat}

theorem Contents.add {d i} (ok : Contents t a ids) (call : raw.Tree.declare a i d = .ok b)
    (word : Word t d) (quiet : posted d = []) : Contents t b ids := by
  have move := Shells.placed call
  have permute := inserted call
  rw [quiet,List.nil_append] at permute
  refine ⟨(permute.append_left _).nodup_iff.mpr ok.distinct,?_,?_,?_⟩
  · rw [move.groups];exact ok.editing
  · rw [move.groups]
    exact fun j m => ok.complete j (permute.mem_iff.mp m)
  intro scope m decl item
  rcases move.prior m item with rfl | ⟨_,original,member⟩
  · exact word
  exact ok.words _ original _ member

theorem Contents.publish {j i} (ok : Contents t a ids)
    (call : raw.Tree.declare a i (.Clauses j) = .ok b)
    (done : Complete t a.groups.val j.val) (free : j.val ∉ ids ++ published a) :
    Contents t b ids := by
  have move := Shells.placed call
  have permute : (published b).Perm (j.val :: published a) := inserted call
  refine ⟨?_,?_,?_,?_⟩
  · have perm := (permute.append_left ids).trans (shift _ _ _)
    exact perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨free,ok.distinct⟩)
  · rw [move.groups];exact ok.editing
  · rw [move.groups]
    intro k mem
    rcases List.mem_cons.mp (permute.mem_iff.mp mem) with rfl | old
    · exact done
    exact ok.complete k old
  intro scope m decl item
  rcases move.prior m item with rfl | ⟨_,original,member⟩
  · trivial
  exact ok.words _ original _ member

theorem Contents.take {j} (ok : Contents t a (j :: ids)) :
    Editing t a.groups.val j ∧ j ∉ ids ++ published a ∧ Contents t a ids := by
  obtain ⟨first,tail⟩ := List.nodup_cons.mp ok.distinct
  exact ⟨ok.editing _ (.head _),first,tail,fun k m => ok.editing k (.tail _ m),ok.complete,ok.words⟩

theorem Contents.change {j} (ok : Contents t a ids)
    (written : published b = published a) (bodies : b.bodies = a.bodies)
    (rest : ∀ k, j ≠ k → b.groups.val[k]? = a.groups.val[k]?)
    (edited : j ∈ ids → Editing t b.groups.val j) (absent : j ∉ published a) :
    Contents t b ids := by
  refine ⟨by rw [written];exact ok.distinct,?_,?_,by rw [bodies];exact ok.words⟩
  · intro k mem
    by_cases same : j = k
    · subst k;exact edited mem
    unfold Editing
    rw [rest k same]
    exact ok.editing k mem
  rw [written]
  intro k mem
  have ne : j ≠ k := fun eq => absent (eq.symm ▸ mem)
  unfold Complete
  rw [rest k ne]
  exact ok.complete k mem

theorem Contents.newGroup {j : Nat} {g} (ok : Contents t a ids)
    (bodies : b.bodies = a.bodies) (groups : b.groups.val = a.groups.val ++ [g])
    (pos : j = a.groups.val.length) (empty : g.branches.val = [])
    (mode : g.grouping = .Conditional) : Contents t b (j :: ids) := by
  have same : published b = published a := by rw [published,bodies];rfl
  have bounded : ∀ k ∈ ids ++ published a, k < a.groups.val.length := by
    intro k mem
    rcases List.mem_append.mp mem with pending | filed
    · obtain ⟨_,hit,_⟩ := ok.editing _ pending
      exact (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨_,_,_,hit,_⟩ := ok.complete _ filed
    exact (List.getElem?_eq_some_iff.mp hit).choose
  refine ⟨?_,?_,?_,by rw [bodies];exact ok.words⟩
  · rw [same]
    exact List.nodup_cons.mpr ⟨fun m => (Nat.ne_of_lt (bounded _ m)) pos,ok.distinct⟩
  · intro k mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨g,by simp [groups,pos],by simp [Legible,empty],mode⟩
    unfold Editing
    rw [groups,List.getElem?_append_left (bounded _ (List.mem_append_left _ old))]
    exact ok.editing k old
  rw [same]
  intro k mem
  unfold Complete
  rw [groups,List.getElem?_append_left (bounded _ (List.mem_append_right _ mem))]
  exact ok.complete k mem

end RustM4.ParserRoom.Registry
