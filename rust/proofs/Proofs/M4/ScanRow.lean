import Proofs.M4.ScanBody

namespace RustM4.Loading.ScanProof

open Aeneas.Std katlang_kernel modules.discover RustM2 Access.Root

variable {g : graph.Graph} {root : graph.Instance} {keyName : graph.Name}
    {x y : Scan} {n : graph.Node} {c : modules.discover.Context}

set_option maxHeartbeats 1600000 in
theorem row (rule : OnlyInClauses g root keyName) (ok : Good g root keyName x)
    (place : c.branch = none → Outside g root (.term n))
    (run : Scan.row x g n c = .ok y) : Good g root keyName y := by
  unfold Scan.row at run
  obtain ⟨e,get,run⟩ := returned run
  obtain ⟨o,site,run⟩ := returned run
  cases o with
  | none =>
    cases t : e.term <;> rw [t] at run
    case Block id =>
      obtain ⟨d,lower,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      cases Result.ok_injective run
      exact ok.add (x := .Body id d) (fun clear => Outside.block (place ((sibling lower).trans clear))
        ((Admit.expr_iff ..).mp get) t) push
    all_goals
      obtain ⟨p,push,run⟩ := returned run
      cases Result.ok_injective run
      exact ok.add (x := .Children n c 0#usize) place push
  | some args =>
    rw [ok.directive] at site
    have marked : c.branch.isSome = true := by
      cases b : c.branch
      · exact (not_directive (place b) rule site).elim
      rfl
    obtain ⟨f,_,run⟩ := returned run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨ok.directive,?_,ok.work⟩
    have earlier := ok.sites
    simp [Deferred,appended push,marked] at earlier ⊢
    exact earlier

theorem operand {e i m pos} (rule : OnlyInClauses g root keyName)
    (read : g.nodes.val[n.val]? = some e) (place : Outside g root (.term n))
    (get : walk.child g e.term i = .ok (some (m,pos))) (written : pos ≠ .Fallback) :
    Outside g root (.term m) := by
  obtain ⟨xs,edges⟩ := rule.operands _ _ place read
  obtain ⟨o,step,atI⟩ := Ownership.child_order edges i
  cases Result.ok_injective (step.symm.trans get)
  exact .inside place read edges (List.mem_of_getElem? atI.symm) written

set_option maxHeartbeats 1600000 in
theorem step {task : Task} (rule : OnlyInClauses g root keyName)
    (ok : Good g root keyName x) (next : Valid g root task)
    (run : Scan.step x g task = .ok y) : Good g root keyName y := by
  unfold Scan.step at run
  cases task with
  | Body => exact body ok next run
  | Row => exact row rule ok next run
  | Children n c i =>
    obtain ⟨e,read,run⟩ := returned run
    obtain ⟨o,get,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ok
    | some pair =>
      obtain ⟨m,pos⟩ := pair
      obtain ⟨j,_,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      have more := ok.add (x := .Children n c j) next push
      obtain ⟨b,tag,run⟩ := returned run
      cases b
      · have written : pos ≠ .Fallback := fun eq => by rw [eq] at tag; cases Result.ok_injective tag
        rw [ite_eq_right Bool.false_ne_true] at run
        obtain ⟨d,sub,run⟩ := returned run
        obtain ⟨u,add,run⟩ := returned run
        cases Result.ok_injective run
        have enter : Valid g root (.Row m d) := fun clear =>
          operand rule ((Admit.expr_iff ..).mp read) (next ((nested sub).symm.trans clear)) get written
        exact Good.add (s := {x with work := p}) more enter add
      rw [ite_eq_left rfl] at run
      cases Result.ok_injective run
      exact more

end RustM4.Loading.ScanProof
