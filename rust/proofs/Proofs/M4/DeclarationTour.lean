import Proofs.M4.VisitedEnd
import Proofs.M4.Crossings

/-! The encounter list is the parent-last tour. Each first visit pays
for all outgoing child positions once, including back references to
earlier handles. No bound on a recursive call count is assumed. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {seen : List Part}

theorem Finishes.last {xs : List Part} {p : Part} (h : Finishes d (xs ++ [p])) :
    ∀ e ∈ d.children p, e.part ∈ xs := by
  generalize eq : xs ++ [p] = zs at h
  cases h with
  | start => simp at eq
  | next _ kids =>
    obtain ⟨rfl,same⟩ := List.append_inj' eq rfl
    cases List.singleton_inj.mp same
    exact kids

theorem declaration_tour {w : Work} {s : Order} {i jobs xs n} (table : Table g d)
    {a : Diagram} (safe : ∀ p ∈ d.nodes, p ∈ a.nodes ∧ Below a p 300 ∧ (d.children p).Perm (a.edges p))
    (t : Tracked d i seen) (log : Tally g d seen s)
    (stack : Stack w jobs) (queue : Dispatch d seen s jobs xs n)
    (f : Progress d a seen s.after.val jobs) :
    ∃ r out, visit g w s i = .ok r ∧ Tour d seen xs out ∧ out.Nodup ∧
      Crossings d seen xs out s.shared r.shared ∧
      Tally g d out r ∧ Finishes d r.after.val ∧ out.Perm r.after.val := by
  generalize size : ParentGraph.rank d seen n = k
  induction k using Nat.strong_induction_on generalizing seen w s i jobs xs n with
  | ind k ih =>
    have length := t.bound
    have cap := table.space.parts
    cases queue with
    | @enter rest ps m p mem after width =>
      rcases mark_space (by omega) t mem with ⟨old,used⟩|⟨fresh,j,put,extend⟩
      · obtain ⟨u,j,step,tail,seenAgain,put⟩ := again stack used table mem log
        have lt : ParentGraph.rank d seen m < k := by unfold ParentGraph.rank at size ⊢;omega
        obtain ⟨r,out,run,done,one,edges,writes⟩ := ih _ lt t seenAgain tail (.inspect after width) (f.again old) rfl
        exact ⟨r,out,step.trans run,.skip old done,one,edges.skipped done old put,writes⟩
      · obtain ⟨u,a,step,tasks,record,eq,marks⟩ := add stack put extend table log width
        have lt := decrease_bound (n := m) table.bounded mem extend
        rw [size] at lt
        have fits : (.More p 0#usize::rest).length + a.after.val.length = (seen ++ [p]).length := by
          simp [eq];omega
        obtain ⟨r,out,run,done,one,edges,writes⟩ := ih _ lt extend record tasks
          (.inspect (.more mem after) fits) (by rw [eq]; exact f.start) rfl
        have dest : pending d p 0#usize = destinations d p := by simp [pending,destinations]
        rw [dest] at done edges
        exact ⟨r,out,step.trans run,.enter fresh done,one,.added fresh edges marks,writes⟩
    | inspect idle width =>
      cases idle with
      | nil => exact ⟨s,seen,done stack _ _ _,.halt,t.unique,.empty d seen s.shared,log,f.endAll⟩
      | @more rest ps m p j mem after =>
        have read := Structural.child (table.read p mem) j
        simp only [List.length_cons] at width
        cases edge : (d.children p)[j.val]? with
        | none =>
          rw [edge] at read
          obtain ⟨_,below,perm⟩ := safe p mem
          have ended := f.endNode edge below perm
          have first : p ∈ seen := f.owner.mem_iff.mpr (by simp [trail])
          obtain ⟨u,z,step,tail,current,kept,marks⟩ :=
            close stack read table log length (by omega) first ended.order.last i
          have lt : ParentGraph.rank d seen m < k := by
            unfold ParentGraph.rank at size ⊢
            unfold remaining at size
            omega
          obtain ⟨r,out,run,done,one,edges,writes⟩ := ih _ lt t current tail
            (.inspect after (by simp [kept];omega))
            (by rw [kept]; exact ended) rfl
          have empty : pending d p j = [] := by
            simp [pending,List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp edge)]
          rw [marks] at edges
          rw [empty,List.nil_append]
          exact ⟨r,out,step.trans run,done,one,edges,writes⟩
        | some a =>
          rw [edge] at read
          obtain ⟨u,step,tasks⟩ := follow stack read s i (by omega)
          obtain ⟨incAt,next,before⟩ := further edge (table.bounded _ mem)
          have lt : ParentGraph.rank d seen (m + remaining d p (inc j) + 1) < k := by
            unfold ParentGraph.rank remaining at size ⊢
            omega
          obtain ⟨r,out,run,done,one,edges,writes⟩ := ih _ lt t log tasks
            (.enter (table.closed _ mem _ (List.mem_of_getElem? edge)) (.more mem after)
              (by simpa)) (f.descend edge ((safe p mem).2.2.mem_iff.mp
                (List.mem_of_getElem? edge)) incAt) rfl
          have link : pending d p j = a.part :: pending d p (inc j) := by
            simp only [pending,next,List.map_cons]
          rw [link,List.cons_append]
          exact ⟨r,out,step.trans run,done,one,edges,writes⟩

end RustM4.Admit.Walk
