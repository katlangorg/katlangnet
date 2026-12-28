import Proofs.M4.Advice

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {a : Assignment} {s : Reading} {it j : Cursor Key} {k : Key} {x : Choice}

def vacancy (prev : Option Usize) (x : Choice) (i : Usize) : Option Usize :=
  match prev,x with
  | none,none => some i
  | _,_ => prev

abbrev force := signature.search.Assignment.force_loop

private theorem note (x : Choice) (i : Usize) (prev : Option Usize) (j : Cursor Key) :
    (if core.option.Option.is_none x then
       (do let v ← if core.option.Option.is_none prev then Result.ok (some i) else Result.ok prev
           Result.ok (v,j))
     else Result.ok (prev,j)) = Result.ok (vacancy prev x i,j) := by
  cases prev <;> cases x <;> simp [core.option.Option.is_none,vacancy]

/- At one position the only two ways to reduce the search are a
fixed class in conflict with a settled cell and a newly forced bit. -/
set_option maxHeartbeats 1500000 in
theorem prompt (get : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Key) it = .ok (some (it.count,k),j))
    (index : a.values.val[it.count.val]? = some x) (bound : k.val < s.cells.val.length)
    (support : Bool) (prev : Option Usize) (changed : Bool) :
    force it a s support prev changed =
      match advice support x (known s k) with
      | none => force j a s support (vacancy prev x it.count) changed
      | some v =>
        match x with
        | none =>
          do
          let b ← signature.search.Assignment.set a it.count v
          force j b s support (vacancy prev x it.count) true
        | some z =>
          if z = v then force j a s support (vacancy prev x it.count) changed
          else .ok (.Reject,a) := by
  obtain ⟨waiting,r,pending,reading,val⟩ := observed bound
  unfold force
  rw [signature.search.Assignment.force_loop.eq_def it a s support prev changed,get,bind_ok]
  have hole := note x it.count prev j
  simp at hole
  simp [fetch,index,hole,pending]
  cases waiting with
  | true =>
    cases support <;> simp [val,advice]
  | false =>
    cases r with
    | none => cases support <;> simp [val,advice,reading]
    | some ans =>
      have nonempty : signature.rounds.nonempty ans = .ok (flag ans) := rfl
      simp only [reading,nonempty,val,Option.map_some,bind_ok]
      cases x with
      | none => cases support <;> cases q : flag ans <;> simp [advice]
      | some b => cases b <;> cases support <;> cases q : flag ans <;> simp [advice]

end RustM4.Support
