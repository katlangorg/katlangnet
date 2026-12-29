import Proofs.M4.FamilyInsert

/-! A group mutation leaves the earlier declarations intact. Appending
an arm requires an outstanding permission. Closing an ordinary group
requires exactly one arm. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

open declarations

variable {t : Units} {a b : raw.Tree} {ts us : Directory}
  {xs : List Action} {x : Action} {s u : Stack} {ids : List Nat}

variable {j : raw.Group} {g : raw.Clauses} {back : raw.Clauses → raw.Tree}

theorem changed (call : groups.Tree.clauses_mut a j = .ok (g,back)) :
    a.groups.val[j.val]? = some g ∧
    ∀ z, (back z).bodies = a.bodies ∧ (back z).groups.val = a.groups.val.set j.val z := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Clauses)
      a.groups.slice j = .ok (a.groups.val[j.val]?,a.groups.slice.set_opt j) := RustM3.update _ _
  simp only [groups.Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.groups.val[j.val]? with
  | none => simp [hit] at call
  | some t =>
    rw [hit] at call
    cases Result.ok_injective call
    exact ⟨rfl,fun _ => ⟨rfl,write_val ..⟩⟩

theorem Contents.append (ok : Contents t a ids) (activeId : j.val ∈ ids)
    (call : groups.Tree.clauses_mut a j = .ok (g,back)) {c more}
    (add : alloc.vec.Vec.push g.branches c = .ok more)
    (word : Words.Within t c.name) (small : c.parameters.val < Usize.max) (marker) :
    Contents t (back {g with branches := more,marker}) ids := by
  obtain ⟨hit,put⟩ := changed call
  obtain ⟨_,read,names,mode⟩ := ok.editing _ activeId
  cases Option.some.inj (hit.symm.trans read)
  let next := {g with branches := more,marker}
  obtain ⟨bodies,groups⟩ := put next
  apply ok.change (j := j.val) (by rw [published,bodies];rfl) bodies
  · intro k ne
    rw [groups,List.getElem?_set_ne ne]
  · intro _
    refine ⟨next,?_,?_,mode⟩
    · rw [groups,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose]
    intro x mem
    change x ∈ more.val at mem
    rw [Host.pushedAny add] at mem
    rcases List.mem_append.mp mem with old | last
    · exact names x old
    cases List.mem_singleton.mp last
    exact ⟨word,small⟩
  exact fun mem => (List.nodup_append.mp ok.distinct).2.2 _ activeId _ mem rfl

theorem Contents.ordinary (ok : Contents t a (j.val :: ids))
    (call : groups.Tree.clauses_mut a j = .ok (g,back)) (single : g.branches.val.length = 1) :
    let b := back {g with grouping := .Ordinary}
    Contents t b ids ∧ Complete t b.groups.val j.val ∧ j.val ∉ ids ++ published b := by
  obtain ⟨⟨_,read,legible,_⟩,free,rest⟩ := ok.take
  obtain ⟨hit,put⟩ := changed call
  cases Option.some.inj (hit.symm.trans read)
  let next := {g with grouping := raw.Grouping.Ordinary}
  obtain ⟨bodies,groups⟩ := put next
  have same : published (back next) = published a := by rw [published,bodies];rfl
  have apart := mt List.mem_append.mpr free
  obtain ⟨head,singleton⟩ := List.length_eq_one_iff.mp single
  refine ⟨rest.change (j := j.val) same bodies ?_ (fun mem => False.elim (apart (.inl mem)))
    (fun mem => apart (.inr mem)),⟨next,head,[],?_,legible,singleton,fun _ => rfl⟩,?_⟩
  · intro k ne
    rw [groups,List.getElem?_set_ne ne]
  · rw [groups,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose]
  rw [same]
  exact free

end RustM4.ParserRoom.Registry
