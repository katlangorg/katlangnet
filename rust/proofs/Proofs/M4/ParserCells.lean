import Proofs.M4.ParserEntries

/-! Inspect the contents of successful reads and carry the address
predicate through in-place updates. Rebinding may change a mode but
must preserve the bound on the name actually written into the slot. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 RustM2

variable {t : Units} {d : raw.Document} {a b : raw.Tree}

theorem Entries.expr {i e} (ok : Entries t d a) (read : raw.Tree.expr a i = .ok e) :
    Argument t d e.form := by
  simp only [raw.Tree.expr,fetch,deref_val,bind_ok] at read
  cases h : a.nodes.val[i.val]? with
  | none => simp [h] at read
  | some value =>
    rw [h] at read
    cases Result.ok_injective read
    exact ok.nodes _ (List.mem_of_getElem? h)

theorem Entries.scope {i s} (ok : Entries t d a) (read : raw.Tree.scope a i = .ok s) :
    s.opens.val < Usize.max ∧ s.output.val < Usize.max := by
  simp only [raw.Tree.scope,fetch,deref_val,bind_ok] at read
  cases h : a.bodies.val[i.val]? with
  | none => simp [h] at read
  | some value =>
    rw [h] at read
    cases Result.ok_injective read
    exact ok.scopes _ (List.mem_of_getElem? h)

theorem Entries.pattern_list {i v} (ok : Entries t d a)
    (read : raw.Tree.pattern_list a i = .ok v) : ∀ x ∈ v.val, Head t d x := by
  simp only [raw.Tree.pattern_list,fetch,deref_val,bind_ok] at read
  cases h : a.patterns.val[i.val]? with
  | none => simp [h] at read
  | some value =>
    rw [h] at read
    cases Result.ok_injective read
    rw [deref_val]
    exact ok.patterns _ (List.mem_of_getElem? h)

theorem Entries.pattern {i j x} (ok : Entries t d a)
    (read : raw.Tree.pattern a i j = .ok x) : Head t d x := by
  rw [raw.Tree.pattern] at read
  obtain ⟨v,hit,read⟩ := returned read
  rw [fetch,bind_ok] at read
  cases h : v.val[j.val]? with
  | none => simp [h] at read
  | some value =>
    rw [h] at read
    cases Result.ok_injective read
    exact ok.pattern_list hit _ (List.mem_of_getElem? h)

private theorem edit_cell {α : Type} (v : Vec α) (i : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _

theorem Entries.declare {i x} (ok : Entries t d a)
    (decl : raw.Tree.declare a i x = .ok b) : Entries t d b := by
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,edit_cell,
    bind_ok,uncurry_apply_pair] at decl
  cases hit : a.bodies.val[i.val]? with
  | none => simp [hit] at decl
  | some s =>
    rw [hit] at decl
    obtain ⟨v,_,decl⟩ := returned decl
    cases Result.ok_injective decl
    have before := ok.scopes s (List.mem_of_getElem? hit)
    refine ⟨ok.nodes,ok.patterns,?_⟩
    exact slot_update (P := fun u => u.opens.val < Usize.max ∧ u.output.val < Usize.max)
      (i := i) (x := {s with declarations := v}) ok.scopes before

theorem Entries.parameters {i} (ok : Entries t d a)
    (call : raw.Tree.parameters a = .ok (i,b)) : Entries t d b ∧ i.val < Usize.max := by
  rw [raw.Tree.parameters] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨⟨ok.nodes,?_,ok.scopes⟩,push_slot push⟩
  intro ps mem
  change ps ∈ v.val at mem
  rw [Host.pushedAny push] at mem
  rcases List.mem_append.mp mem with old | last
  · exact ok.patterns _ old
  cases List.mem_singleton.mp last
  simp [alloc.vec.Vec.new]

theorem Entries.push_pattern {i x} (ok : Entries t d a)
    (add : raw.Tree.push_pattern a i x = .ok b) (safe : Head t d x) : Entries t d b := by
  simp only [raw.Tree.push_pattern,lift,alloc.vec.Vec.deref_mut,edit_cell,
    bind_ok,uncurry_apply_pair] at add
  cases hit : a.patterns.val[i.val]? with
  | none => simp [hit] at add
  | some ps =>
    rw [hit] at add
    obtain ⟨v,push,add⟩ := returned add
    cases Result.ok_injective add
    refine ⟨ok.nodes,slot_update (i := i) (x := v) ok.patterns ?_,ok.scopes⟩
    intro y mem
    rw [Host.pushedAny push] at mem
    rcases List.mem_append.mp mem with old | last
    · exact ok.patterns _ (List.mem_of_getElem? hit) y old
    cases List.mem_singleton.mp last
    exact safe

theorem Entries.rebind {i j x} (ok : Entries t d a)
    (add : raw.Tree.rebind a i j x = .ok b) (safe : Words.Within t x.name) :
    Entries t d b := by
  simp only [raw.Tree.rebind,lift,alloc.vec.Vec.deref_mut,edit_cell,
    bind_ok,uncurry_apply_pair] at add
  cases hit : a.patterns.val[i.val]? with
  | none => simp [hit] at add
  | some ps =>
    simp only [hit] at add
    cases found : ps.val[j.val]? with
    | none => simp [found] at add
    | some old =>
      rw [found] at add
      cases Result.ok_injective add
      have prior := ok.patterns _ (List.mem_of_getElem? hit)
      exact ⟨ok.nodes,slot_update (i := i) (x := write ps j (.Bind x)) ok.patterns
        (slot_update (P := Head t d) (i := j) (x := raw.Pattern.Bind x) prior safe),ok.scopes⟩

end RustM4.ParserRoom
