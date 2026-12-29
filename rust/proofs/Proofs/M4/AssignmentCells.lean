import Proofs.M4.AssignmentBook

/-! Inspect the actual vector writes, including the recovery rewrite
of a binder. Unlike assignment parsing, general pattern parsing may
append a non-binder. That write requires an unreserved index. -/

namespace RustM4.ParserRoom.Targets

open Aeneas.Std katlang_kernel RustM3 RustM2 parser

variable {a b : raw.Tree} {xs : List Action} {i j : Usize}

private theorem access_cell {α : Type} (v : Vec α) (i : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _

theorem parameters (call : raw.Tree.parameters a = .ok (i,b)) :
    Keeps a b ∧ i.val = a.patterns.val.length ∧ Names b i.val := by
  rw [raw.Tree.parameters] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have add := Host.pushedAny push
  refine ⟨⟨rfl,?_,?_⟩,rfl,?_⟩
  · change _ ≤ v.val.length
    rw [add,List.length_append]
    omega
  · rintro k ⟨u,hit,all⟩
    refine ⟨u,?_,all⟩
    change v.val[k]? = _
    rw [add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]
  refine ⟨alloc.vec.Vec.new raw.Pattern,?_,?_⟩
  · change v.val[a.patterns.val.length]? = _
    simp [add]
  · simp [alloc.vec.Vec.new]

private theorem retain {u v : Vec raw.Pattern} {k : Nat}
    (hit : a.patterns.val[i.val]? = some u) (orig : Names a k)
    (next : i.val = k → (∀ x ∈ u.val, binding x) → ∀ x ∈ v.val, binding x) :
    Names {a with patterns := write a.patterns i v} k := by
  obtain ⟨w,old,all⟩ := orig
  by_cases eq : i.val = k
  · subst k
    rw [hit] at old
    cases Option.some.inj old
    refine ⟨v,?_,next rfl all⟩
    simp [write_val,(List.getElem?_eq_some_iff.mp hit).choose]
  exact ⟨w,by simp [write_val,eq,old],all⟩

theorem rebind {x} (call : raw.Tree.rebind a i j x = .ok b) : Keeps a b := by
  simp only [raw.Tree.rebind,lift,alloc.vec.Vec.deref_mut,access_cell,bind_ok,uncurry_apply_pair] at call
  cases hit : a.patterns.val[i.val]? with
  | none => simp [hit] at call
  | some u =>
    simp only [hit] at call
    cases found : u.val[j.val]? with
    | none => simp [found] at call
    | some old =>
      rw [found] at call
      cases Result.ok_injective call
      refine ⟨rfl,?_,fun _ h => retain (v := write u j (.Bind x)) hit h ?_⟩
      · change _ ≤ (write a.patterns i (write u j (.Bind x))).val.length
        simp [write_val]
      exact fun _ prior => slot_update (P := binding) (i := j) (x := raw.Pattern.Bind x) prior trivial

private theorem append_at {x} (call : raw.Tree.push_pattern a i x = .ok b) :
    written b = written a ∧ b.patterns.val.length = a.patterns.val.length ∧
    ∀ k, Names a k → (i.val = k → binding x) → Names b k := by
  simp only [raw.Tree.push_pattern,lift,alloc.vec.Vec.deref_mut,access_cell,bind_ok,uncurry_apply_pair] at call
  cases hit : a.patterns.val[i.val]? with
  | none => simp [hit] at call
  | some u =>
    rw [hit] at call
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨rfl,?_,fun _ h safe => retain (v := v) hit h ?_⟩
    · change (write a.patterns i v).val.length = _
      simp [write_val]
    intro same prior y mem
    rw [Host.pushedAny push] at mem
    rcases List.mem_append.mp mem with old | last
    · exact prior _ old
    cases List.mem_singleton.mp last
    exact safe same

theorem push_bind {x} (call : raw.Tree.push_pattern a i (.Bind x) = .ok b) : Keeps a b := by
  obtain ⟨saved,size,valid⟩ := append_at call
  exact ⟨saved,size.ge,fun k h => valid k h (fun _ => trivial)⟩

theorem Guarded.push {x} (h : Guarded a xs) (free : Writable a xs i.val)
    (call : raw.Tree.push_pattern a i x = .ok b) : Guarded b xs ∧ Writable b xs i.val := by
  obtain ⟨saved,size,valid⟩ := append_at call
  have same : reserved b xs = reserved a xs := by rw [reserved,saved];rfl
  have keep : ∀ k, Writable a xs k → Writable b xs k := by
    intro k before
    rwa [Writable,size,same]
  refine ⟨⟨by rw [same];exact h.distinct,?_,fun k m => keep k (h.editable k m)⟩,keep _ free⟩
  intro k mem
  rw [same] at mem
  exact valid _ (h.assigned _ mem) fun eq => (free.2 (eq.symm ▸ mem)).elim

end RustM4.ParserRoom.Targets
