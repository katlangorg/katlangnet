import Relations.M4.Rows
import Proofs.M4.Cardinality

/-! Detection of stale row metadata, on all sizes of property lists. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel RustM2

private theorem lost (right : Slice graph.Member) {xs : List graph.Member}
    {i : Cursor graph.Member} (h : Rest i.iter xs)
    (length : i.count.val + xs.length ≤ Usize.max) :
    exposure.rows.same_members_loop i right false = .ok false := by
  induction xs generalizing i with
  | nil => rw [exposure.rows.same_members_loop,last h]; simp
  | cons x xs ih =>
    obtain ⟨j,get,tail,count⟩ := RustM4.advance (it := i) h length
    simp only [List.length_cons] at length
    have step := ih (i := j) tail (by omega)
    rw [exposure.rows.same_members_loop,get,bind_ok]
    simp [fetch,step]
    cases right.val[i.count.val]? <;> rfl

private theorem matching (right : Slice graph.Member) {xs : List graph.Member}
    {i : Cursor graph.Member} (h : Rest i.iter xs)
    (length : i.count.val + xs.length = right.val.length) :
    exposure.rows.same_members_loop i right true =
      .ok (decide (xs = right.val.drop i.count.val)) := by
  induction xs generalizing i with
  | nil =>
    rw [exposure.rows.same_members_loop,last h]
    simp [show i.count.val = right.val.length by simpa using length]
  | cons x xs ih =>
    obtain ⟨j,get,tail,count⟩ := RustM4.advance (it := i) h (length.trans_le right.property)
    simp only [List.length_cons] at length
    have lt : i.count.val < right.val.length := by omega
    have len : j.count.val + xs.length = right.val.length := by omega
    rw [exposure.rows.same_members_loop,get,bind_ok]
    have other := lost right (i := j) tail (len.trans_le right.property)
    have step := ih (i := j) tail len
    by_cases same : x = right.val[i.count.val]
    · simp [fetch,lt,same,step,count]
      rw [List.drop_eq_getElem_cons lt,List.cons.injEq]
      simp
    · simp [fetch,lt,other,show x.val ≠ right.val[i.count.val].val from mt eqval.mpr same]
      rw [List.drop_eq_getElem_cons lt,List.cons.injEq]
      exact fun he => same he.1

theorem same_members (left right : Slice graph.Member) :
    exposure.rows.same_members left right = .ok (decide (left.val = right.val)) := by
  let i : Cursor graph.Member := ⟨⟨left,0⟩,0#usize⟩
  have rest : Rest i.iter left.val := by simp [Rest,i]
  have zero : i.count.val = 0 := rfl
  simp only [exposure.rows.same_members,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,eqval,Slice.len_val]
  by_cases h : left.val.length = right.val.length
  · have m := matching right (i := i) rest (by rw [zero,Nat.zero_add,h])
    rw [zero,List.drop_zero] at m
    simpa only [h,decide_true] using m
  have ne : left.val ≠ right.val := fun e => h (congrArg List.length e)
  have m := lost right (i := i) rest (by rw [zero,Nat.zero_add]; exact left.property)
  simpa only [h,ne,decide_false] using m

theorem body {g : graph.Graph} {root : graph.Instance} {a : graph.Algorithm}
    (read : g.bodies.val[root.val]? = some a) : graph.Graph.body g root = .ok a := by
  have d : (alloc.vec.Vec.deref g.bodies).val = g.bodies.val := Slice.from_val _ _
  simp [graph.Graph.body,fetch,d,read]

theorem check (r : exposure.rows.RowInputs) {g : graph.Graph} {root : graph.Instance}
    {a : graph.Algorithm} (read : g.bodies.val[root.val]? = some a) :
    ∃ b, exposure.rows.RowInputs.matches r g root = .ok b ∧ (b = true ↔ Current r root a) := by
  have dl : (alloc.vec.Vec.deref a.properties).val = a.properties.val := Slice.from_val _ _
  have dr : (alloc.vec.Vec.deref r.properties).val = r.properties.val := Slice.from_val _ _
  simp only [exposure.rows.RowInputs.matches,body read,bind_ok,bne_iff_ne,
    same_members,dl,dr]
  by_cases own : root = r.root
  case neg => simp [Current,own]
  rw [ite_eq_right (not_not.mpr own)]
  by_cases id : a.identity = r.identity
  case neg => simp [Current,id]
  rw [ite_eq_right (not_not.mpr id)]
  by_cases ops : a.opens = r.opens
  case neg => simp [Current,ops]
  rw [ite_eq_right (not_not.mpr ops)]
  by_cases rows : a.output = r.output
  case neg => simp [Current,rows]
  rw [ite_eq_right (not_not.mpr rows)]
  by_cases ps : a.parameters = r.parameters
  case neg => simp [Current,ps]
  rw [ite_eq_right (not_not.mpr ps)]
  split
  next different =>
    have ne : a.properties.val ≠ r.properties.val := by
      intro he
      apply different
      simp [he]
    exact ⟨_,rfl,by simp [Current,ne]⟩
  cases k : a.kind <;>
    simp [Current,k,own,id,ops,rows,ps]

theorem gate (e : exposure.Exposure) {g : graph.Graph} {root : graph.Instance}
    {a : graph.Algorithm} {ps : Vec graph.Pattern} (read : g.bodies.val[root.val]? = some a)
    (patterns : g.patterns.val[a.parameters.val]? = some ps) :
    ∃ out, exposure.rows.Exposure.gate e g root = .ok out ∧
      (∀ i, out = .Before i ↔ ∃ r, e.rows = some r ∧ Current r root a ∧ r.first = i) ∧
      (¬ (∃ r, e.rows = some r ∧ Current r root a) →
        out = if Cardinality.required ps.val then .Whole a.parameters else .Ready) := by
  have arity := Cardinality.requires g _ ps patterns
  cases stored : e.rows with
  | none =>
    cases req : Cardinality.required ps.val <;>
      simp [exposure.rows.Exposure.gate,stored,body read,arity,req]
  | some r =>
    obtain ⟨b,run,same⟩ := check r read
    cases b
    · have h : ¬Current r root a := fun x => Bool.false_ne_true (same.mpr x)
      cases req : Cardinality.required ps.val <;>
        simp [exposure.rows.Exposure.gate,stored,body read,arity,req,run,h]
    · simp [exposure.rows.Exposure.gate,stored,run,same.mp rfl]

end RustM4.Rows
