import Proofs.M4.UniqueDemand

/-! The plan carries the first active read of each callee identity.
Incomplete guards do not mark a callee as visited. This matters when an
unconditional reference to the same binding occurs later. -/

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {s : signature.Selection} {eq : signature.Equation}

private theorem collect {j : Usize} {rs} (reads : eq.reads.val.drop j.val = rs)
    (bound : ∀ r ∈ rs, Bound s g r.reference)
    {seen t} (ok : Aligned t) (known : Known t seen)
    {d : Vec Demand} (space : d.val.length + rs.length ≤ Usize.max)
    (room : t.entries.val.length + rs.length ≤ Usize.max) :
    ∃ deps, signature.seal.Selection.plan_loop s.finished s.system s.plans s.forms s.bundles s.gates s.cycles
        s.answers s.refusals s.ranges s.rounds s.classifications s.interrupted g eq d t j = .ok (eq.own,deps) ∧
      deps.val = d.val ++ targets s g rs seen := by
  induction rs generalizing j seen t d with
  | nil =>
    have ended := List.getElem?_eq_none (List.drop_eq_nil_iff.mp reads)
    rw [signature.seal.Selection.plan_loop]
    exact ⟨d,by simp [fetch,ended],by simp [targets]⟩
  | cons r rs ih =>
    obtain ⟨get,tail⟩ := advance eq.reads reads
    have read := bound r (.head _)
    have later : ∀ k ∈ rs, Bound s g k.reference := fun k h => bound k (.tail _ h)
    simp only [List.length_cons] at room space
    rw [signature.seal.Selection.plan_loop]
    cases take : active s r
    · obtain ⟨out,next,size⟩ := ih tail later ok known (d := d) (by omega) (by omega)
      refine ⟨out,?_,by simpa [targets,take] using size⟩
      cases test : r.guard with
      | none => simp [active,test] at take
      | some k =>
        have mode : opened s k = false := by simpa [active,test] using take
        simp [fetch,get,test,role,enabled,mode,lift,next]
    obtain ⟨b,u,insert,valid,new,more,len⟩ := once ok known r.identity (by omega)
    have cap : u.entries.val.length + rs.length ≤ Usize.max := by omega
    cases b
    · have earlier : r.identity ∈ seen := by simpa using new
      obtain ⟨out,next,size⟩ := ih tail later valid more (d := d) (by omega) cap
      refine ⟨out,?_,by simpa [targets,take,earlier] using size⟩
      cases test : r.guard with
      | none => simp [fetch,get,test,role,enabled,lift,insert,next]
      | some k =>
        have mode : opened s k = true := by simpa [active,test] using take
        simp [fetch,get,test,role,enabled,mode,lift,insert,next]
    have first : r.identity ∉ seen := new.mp rfl
    cases yes : requested s g r.reference with
    | none =>
      obtain ⟨out,next,size⟩ := ih tail later valid more (d := d) (by omega) cap
      refine ⟨out,?_,by simpa [targets,take,first,yes] using size⟩
      cases test : r.guard with
      | none => simp [fetch,get,test,role,enabled,lift,insert,demand read,yes,next]
      | some k =>
        have mode : opened s k = true := by simpa [active,test] using take
        simp [fetch,get,test,role,enabled,mode,lift,insert,demand read,yes,next]
    | some use =>
      obtain ⟨v,push,add⟩ := RustM2.push d use (by omega)
      obtain ⟨out,next,size⟩ := ih tail later valid more (d := v) (by simp [add]; omega) cap
      refine ⟨out,?_,by simpa [targets,take,first,yes,add] using size⟩
      cases test : r.guard with
      | none => simp [fetch,get,test,role,enabled,lift,insert,demand read,yes,push,next]
      | some k =>
        have mode : opened s k = true := by simpa [active,test] using take
        simp [fetch,get,test,role,enabled,mode,lift,insert,demand read,yes,push,next]

theorem plan {k : signature.Key} (stored : s.system.equations.val[k.val]? = some eq)
    (valid : ∀ r ∈ eq.reads.val, Bound s g r.reference) (parameters : graph.Patterns) :
    ∃ v, signature.seal.Selection.plan s g k parameters =
      .ok ⟨eq.own,parameters,v⟩ ∧ v.val = targets s g eq.reads.val [] := by
  have equation : signature.System.equation s.system k = .ok eq :=
    by simp [signature.System.equation,fetch,stored]
  obtain ⟨t,create,ok,len,exactAt⟩ := Ownership.empty Unit
  have empty : Known t [] := by
    intro i
    exact ⟨by simp,fun old => nomatch (exactAt _ _ _).mpr old⟩
  obtain ⟨out,call,info⟩ := collect (s := s) (g := g) (eq := eq) (j := 0#usize) (by simp)
    valid ok empty (d := alloc.vec.Vec.new _) (by simp) (by simp [len])
  exact ⟨out,by simp [signature.seal.Selection.plan,equation,create,call],by simpa using info⟩

end RustM4.Lifting
