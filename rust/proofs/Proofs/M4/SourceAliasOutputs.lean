import Relations.M4.RoleSequence

/-! Recover the physical outputs from written order, even when a
deconstruction contributes several uses before or after an output.
Only the position is tested. The holder and all its rows stay in
the list traversed by the consumer. -/

namespace RustM4.Configured.AliasTrace

open Aeneas.Std katlang_kernel Ownership

variable {g : graph.Graph} {id : graph.Instance} {i j : Nat}
  {xs ys : List graph.Node} {rs ts : List scope.Row}

def output (r : scope.Row) : Bool :=
  match r.position with
  | .Output _ => true
  | _ => false

private theorem join (left : Consecutive id i xs rs)
    (right : Consecutive id (i + xs.length) ys ts) :
    Consecutive id i (xs ++ ys) (rs ++ ts) := by
  induction left with
  | endAt => simpa using right
  | @next k x tail rest _ ih =>
    apply Consecutive.next
    apply ih
    rw [show k.val + 1 + tail.length = k.val + (x::tail).length by simp; omega]
    exact right

private theorem ordinary (p : Consecutive id i xs rs) : rs.filter output = rs := by
  induction p with
  | endAt => rfl
  | next _ ih => rw [List.filter_cons,ite_eq_left (by rfl),ih]

private theorem assignments (holder : graph.Instance) (ns : List graph.Node) :
    (ns.map (assignment holder)).filter output = [] := by
  induction ns with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.filter_cons,ite_eq_right (by simp [assignment,output]),ih]

private theorem woven {ms : List graph.Member}
    (placed : Woven g id xs ms i j rs) (low : i ≤ xs.length)
    (tail : Consecutive id j (xs.drop j) ts) :
    Consecutive id i (xs.drop i) ((rs ++ ts).filter output) := by
  induction placed with
  | nil => simpa [ordinary tail] using tail
  | skip _ _ _ _ ih => exact ih low tail
  | @holder m v b rest start stop rows pos part rhs _ _ _ _ seq _ ih =>
    have next := ih (by omega) tail
    have count :
        start + ((xs.drop start).take (pos.val - start)).length =
          max start (min pos.val xs.length) := by
      rw [List.length_take,List.length_drop]
      omega
    rw [List.append_assoc,List.filter_append,List.filter_append,
      ordinary seq,assignments,List.append_nil]
    have dropped : xs.drop (max start (min pos.val xs.length)) =
        (xs.drop start).drop (pos.val - start) := by
      rw [List.drop_drop]
      by_cases over : pos.val ≤ xs.length
      · rw [show max start (min pos.val xs.length) = start + (pos.val - start) by omega]
      rw [List.drop_eq_nil_of_le (by omega : xs.length ≤ max start (min pos.val xs.length)),
          List.drop_eq_nil_of_le (by omega : xs.length ≤ start + (pos.val - start))]
    rw [dropped,← count] at next
    have together := join seq next
    rw [List.take_append_drop] at together
    exact together

theorem source_written_outputs {b : graph.Algorithm}
    (written : Written g id rs) (body : g.bodies.val[id.val]? = some b)
    (contents : containsRows g b.output xs) :
    Consecutive id 0 xs (rs.filter output) := by
  obtain ⟨a,ns,_,_,_,here,⟨_,read,rfl⟩,prefixRows,remaining,rfl⟩ := written
  cases Option.some.inj (body.symm.trans here)
  obtain ⟨_,stored,rfl⟩ := contents
  cases Option.some.inj (read.symm.trans stored)
  exact woven prefixRows (Nat.zero_le _) remaining

theorem source_single_output {b : graph.Algorithm} {n : graph.Node}
    (written : Written g id rs) (body : g.bodies.val[id.val]? = some b)
    (contents : containsRows g b.output [n]) :
    rs.filter output = [⟨n,id,.Output 0#usize⟩] := by
  suffices ∀ (start : Nat) (rows : List scope.Row),
      Consecutive id start [n] rows → start = 0 →
        rows = [⟨n,id,.Output 0#usize⟩] from
    this 0 _ (source_written_outputs written body contents) rfl
  intro start rows seq zero
  cases seq with
  | @next i _ _ _ tail =>
    have index : i = 0#usize := UScalar.eq_of_val_eq zero
    subst i
    have done : ∀ {j rows}, Consecutive id j [] rows → rows = [] := by
      intro j rows step
      cases step
      rfl
    rw [done tail]

/-- The consumer tests only the length of the physical output.
All other inputs of the walk, including the complete list of
assignments, are held fixed. -/
theorem source_roles_length {refs : Roles.References} {m : Roles.Inputs}
    {l : scope.Level} {reads : List Roles.Read}
    (walk : Roles.Uses g refs m id l xs rs reads) (same : xs.length = ys.length) :
    Roles.Uses g refs m id l ys rs reads := by
  induction walk with
  | none => exact .none
  | next stored present read path _ ih =>
    refine .next stored present read ?_ ih
    simpa only [Roles.row,same] using path

end RustM4.Configured.AliasTrace
