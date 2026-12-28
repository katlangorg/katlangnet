import Proofs.M4.ParentQueue

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural Ownership

variable {g : graph.Graph} {d : Network} {p : Part} {seen : List Part}

theorem trace {w : Work} {v : Found} {i jobs xs n} (spec : Describes g d)
    (t : Tracked d i seen) (eq : v.val = seen.filterMap parent)
    (stack : Stack w jobs) (queue : State d seen jobs xs n) :
    ∃ r out, walkFrom g w v i = .ok r ∧ Tour d seen xs out ∧
      out.Nodup ∧ r.val = out.filterMap parent := by
  generalize size : rank d seen n = k
  induction k using Nat.strong_induction_on generalizing seen w v i jobs xs n with
  | ind k ih =>
    have length := t.bound
    have cap := spec.capacity
    cases queue with
    | @enter rest ps m p mem after width =>
      rcases mark spec t mem with ⟨old,used⟩|⟨fresh,j,add,extend⟩
      · obtain ⟨u,step,tail⟩ := skip stack used g v
        have lt : rank d seen m < k := by unfold rank at size ⊢;omega
        obtain ⟨r,out,run,done,one,writes⟩ := ih _ lt t eq tail (.inspect after width) rfl
        exact ⟨r,out,step.trans run,.skip old done,one,writes⟩
      · obtain ⟨u,a,step,tasks,record⟩ := enter stack add width eq (by omega) g
        have lt := decrease (n := m) spec mem extend
        rw [size] at lt
        have fits : (.More p 0#usize::rest).length ≤ (seen ++ [p]).length := by simpa
        obtain ⟨r,out,run,done,one,writes⟩ := ih _ lt extend record tasks
          (.inspect (.more mem after) fits) rfl
        have dest : pending d p 0#usize = destinations d p := by simp [pending,destinations]
        rw [dest] at done
        exact ⟨r,out,step.trans run,.enter fresh done,one,writes⟩
    | inspect idle width =>
      cases idle with
      | nil => exact ⟨v,seen,finished stack _ _ _,.halt,t.unique,eq⟩
      | @more rest ps m p j mem after =>
        have read := Structural.child (spec.read p mem) j
        simp only [List.length_cons] at width
        cases edge : (d.children p)[j.val]? with
        | none =>
          rw [edge] at read
          obtain ⟨u,step,tail⟩ := stop stack read v i
          have lt : rank d seen m < k := by unfold rank at size ⊢;unfold remaining at size;omega
          obtain ⟨r,out,run,done,one,writes⟩ := ih _ lt t eq tail (.inspect after (by omega)) rfl
          have empty : pending d p j = [] := by
            simp [pending,List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp edge)]
          rw [empty,List.nil_append]
          exact ⟨r,out,step.trans run,done,one,writes⟩
        | some a =>
          rw [edge] at read
          obtain ⟨u,step,tasks⟩ := push stack read (by omega) v i
          obtain ⟨incAt,next,before⟩ := further edge (spec.bounded _ mem)
          have lt : rank d seen (m + remaining d p (inc j) + 1) < k := by
            unfold rank remaining at size ⊢
            omega
          obtain ⟨r,out,run,done,one,writes⟩ := ih _ lt t eq tasks
            (.enter (spec.closed _ mem _ (List.mem_of_getElem? edge)) (.more mem after)
              (by simpa)) rfl
          have link : pending d p j = a.part :: pending d p (inc j) := by
            simp only [pending,next,List.map_cons]
          rw [link,List.cons_append]
          exact ⟨r,out,step.trans run,done,one,writes⟩

end RustM4.ParentGraph
