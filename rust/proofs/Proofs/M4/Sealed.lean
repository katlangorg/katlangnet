import Relations.M4.Sealed
import Proofs.M4.DemandPlan

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel RustM2

variable {s : signature.Selection} {g : graph.Graph}

def replace (s : signature.Selection) (uses : Vec signature.Use) :=
  {s with system := {s.system with uses}}

theorem at_use {i : graph.Node} {u : signature.Use}
    (read : s.system.uses.val[i.val]? = some u) :
    signature.System.at s.system i =
      .ok (u,fun x => {s.system with uses := RustM3.write s.system.uses i x}) := by
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice signature.Use) s.system.uses.slice i =
      .ok (s.system.uses.val[i.val]?,s.system.uses.slice.set_opt i) := RustM3.update _ _
  simp [signature.System.at,lift,alloc.vec.Vec.deref_mut,edit,read,RustM3.write]

theorem same {i : graph.Node} {v : Vec signature.Use}
    (read : s.system.uses.val[i.val]? = v.val[i.val]?) :
    requested s g i = requested (replace s v) g i := by
  unfold requested
  rw [read]
  rfl

theorem bounded {i : graph.Node} {v : Vec signature.Use}
    (read : s.system.uses.val[i.val]? = v.val[i.val]?) (safe : Bound s g i) :
    Bound (replace s v) g i := by
  obtain ⟨u,stored,proof⟩ := safe
  exact ⟨u,read.symm.trans stored,proof⟩

private theorem each (valid : Reads s g)
    {i : graph.Node} {v : Vec signature.Use} {xs ys us}
    (shape : s.system.uses.val = xs ++ us) (pos : i.val = xs.length)
    (doneAt : v.val = ys ++ us) (sameLength : ys.length = xs.length) :
    ∃ z vs, signature.seal.Selection.seal_uses_loop (replace s v) g i =
        .ok (s.finished,s.system.units,s.system.equations,s.system.earlier,z,s.system.signatures,s.system.conflicts,
          s.system.order,s.system.rows,s.plans,s.forms,s.bundles,s.gates,s.cycles,s.answers,
          s.refusals,s.ranges,s.rounds,s.classifications,s.interrupted) ∧
        z.val = ys ++ vs ∧ Marked s g i.val us vs := by
  induction us generalizing i v xs ys with
  | nil =>
    have ended : ¬ i < alloc.vec.Vec.len v := by
      simp [doneAt,pos,sameLength]
    rw [signature.seal.Selection.seal_uses_loop]
    exact ⟨v,[],by simp only [replace,ended,ite_false],doneAt,.endAt⟩
  | cons u us ih =>
    have old : s.system.uses.val[i.val]? = some u := by simp [shape,pos]
    have index : v.val[i.val]? = some u := by simp [doneAt,pos,←sameLength]
    have available := (List.getElem?_eq_some_iff.mp old).choose
    have length := available.trans_le s.system.uses.property
    have validAt := bounded (old.trans index.symm) (valid i available)
    have request := (same (g := g) (old.trans index.symm)).symm
    let x := {u with demand := requested s g i}
    let updated := RustM3.write v i x
    have added : updated.val = (ys ++ [x]) ++ us := by
      have atY := pos.trans sameLength.symm
      rw [RustM3.write_val,doneAt,atY,List.set_append_right _ _ le_rfl]
      simp
    have higher : i < alloc.vec.Vec.len v := (List.getElem?_eq_some_iff.mp index).choose
    have next : (RustM3.Layout.inc i).val = (xs ++ [u]).length := by
      simp [RustM3.Layout.inc_val i length,pos]
    have step : (RustM3.Layout.inc i).val = i.val+1 := RustM3.Layout.inc_val i length
    obtain ⟨z,vs,run,finalList,marked⟩ := ih (i := RustM3.Layout.inc i)
      (by simpa using shape : s.system.uses.val = (xs ++ [u]) ++ us) next added
      (by simp [sameLength])
    rw [step] at marked
    refine ⟨z,x::vs,?_,by simpa using finalList,.next marked⟩
    rw [signature.seal.Selection.seal_uses_loop]
    have edit := at_use (s := replace s v) (i := i) index
    simp only [show (replace s v).system.uses = v from rfl,ite_eq_left higher,demand validAt,
      request,bind_ok,edit,lift]
    exact run

theorem uses_from (valid : Reads s g) (start : Usize) :
    ∃ t, signature.seal.Selection.seal_uses s g start = .ok t ∧ SealedFrom s t g start.val := by
  by_cases range : start.val ≤ s.system.uses.val.length
  · have split := (List.take_append_drop start.val s.system.uses.val).symm
    obtain ⟨z,vs,run,list,marked⟩ := each valid (i := start) (v := s.system.uses)
      split (by simp [Nat.min_eq_left range]) split rfl
    change signature.seal.Selection.seal_uses_loop s g start = _ at run
    exact ⟨replace s z,by simp [signature.seal.Selection.seal_uses,run,replace],rfl,vs,list,marked⟩
  have stop : ¬ start < alloc.vec.Vec.len s.system.uses := by simp; omega
  have le : s.system.uses.val.length ≤ start.val := by omega
  refine ⟨s,?_,rfl,[],by simp [List.take_of_length_le le],?_⟩
  · rw [signature.seal.Selection.seal_uses,signature.seal.Selection.seal_uses_loop]
    simp only [ite_eq_right stop,bind_ok]
    rfl
  rw [List.drop_eq_nil_of_le le]
  exact .endAt

theorem all_uses (valid : Reads s g) :
    ∃ t, signature.seal.Selection.seal_uses s g 0#usize = .ok t ∧ Sealed s t g := by
  obtain ⟨t,run,same,vs,table,marked⟩ := uses_from valid 0#usize
  refine ⟨t,run,same,?_⟩
  simpa [table] using marked

theorem trace {i : graph.Node} {t : signature.Selection} (sealed : Sealed s t g)
    {u : signature.Use} (read : s.system.uses.val[i.val]? = some u) :
    t.system.uses.val[i.val]? = some {u with demand := requested s g i} := by
  have atEach {start before after} (marked : Marked s g start before after)
      {j : Nat} (number : start+j = i.val) (lookup : before[j]? = some u) :
      after[j]? = some {u with demand := requested s g i} := by
    induction marked generalizing j with
    | endAt => simp at lookup
    | @next k v us vs _ ih =>
      cases j with
      | zero =>
        have same : k = i := UScalar.eq_of_val_eq (by simpa using number)
        subst k
        have eq : v = u := Option.some.inj lookup
        subst v
        rfl
      | succ j => exact ih (j := j) (by omega) (by simpa using lookup)
  exact atEach sealed.2 (by simp) read

end RustM4.Lifting
