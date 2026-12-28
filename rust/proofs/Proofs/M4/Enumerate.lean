import Proofs.M4.SearchStopped

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {h : Table} {s : Reading} {d : Domain} {o : Outlook} {read : Votes.Decoding}
variable {env : scope.Scopes} {sys : signature.System} {g : graph.Graph} {r : Votes.Rule}
variable {t : Frontier} {seen : Rows} {left : Masks} {xs : SearchSpace}

/- Each iteration consumes a distinct reference mask, including a
meaningless reading. The prior vote count is strictly below two, so the
increment is safe for every iteration, regardless of the domain size. -/
set_option maxHeartbeats 1600000 in
theorem enumerate_loop (run : Computes o d env sys) (aligned : agrees h o d read)
    (start : o.ready g s) (batch : Batch (policy d o none) d t xs)
    (pool : Pool h xs seen left) (count : Votes.Count read r seen) (less : r.grounded.val < 2)
    (m : budget.Meter) :
    ∃ g' s' clock r', signature.search.Domain.enumerate_loop t d.positions d.keys d.links
        g env sys s m r = .ok (g',s',clock,r') ∧
      (clock.failure = none → o.ready g' s' ∧ Votes.Covered read r' h.rows) := by
  have main := prepare (prior := none) run (by simp)
  have distinct : h.keys.Nodup := by rw [aligned.1];exact run.distinct
  have total := aligned.2.2.2.1
  have shape : d.links.val.length = h.keys.length := congrArg List.length aligned.1.symm
  have question : (policy d o none).goal = h.goal := by
    change Matches d.links.val o.meaning = Matches h.keys h.bits
    rw [aligned.1,aligned.2.2.1]
  generalize eq : mass xs = cost
  induction cost using Nat.strongRecOn generalizing xs g s t r m seen left with
  | ind cost ih =>
    obtain ⟨ans,u,q,b,f,call,final⟩ := scan main start batch m
    rw [signature.search.Domain.enumerate_loop,call,bind_ok]
    cases ans with
    | none =>
      refine ⟨u,q,b,r,rfl,fun good => ?_⟩
      obtain ⟨ready,ys,_,coverage,_⟩ := final.2 good
      rw [shape,question] at coverage
      exact ⟨ready,complete_count distinct total count pool coverage⟩
    | some a =>
      have good : b.failure = none := by
        by_contra error
        cases final.1 error
      obtain ⟨ready,ys,next,coverage,computed⟩ := final.2 good
      rw [shape,question] at coverage
      obtain ⟨closed,width,lower⟩ := coverage.emitted _ rfl
      obtain ⟨mask,present,fit,yes⟩ := arrived coverage distinct pool
      obtain ⟨smaller,rest⟩ := take coverage distinct pool present fit
      have valid := pool.valid mask present
      have atA : o.computed a q := computed _ rfl
      have calculated := (facts distinct aligned atA valid fit).1
      have decrease := lower.trans_eq eq
      cases missing : h.model.keys.any (fun k => cells h mask k == .meaningless) with
      | true =>
        have update : Votes.Count read {r with meaningless := true} (seen ++ [h.row mask]) := by
          rw [confirm distinct total valid yes,ite_eq_left missing]
          exact Votes.no_fact count
        obtain ⟨g',s',clock,r',call',done⟩ := ih _ decrease ready next rest update less b rfl
        refine ⟨g',s',clock,r',?_,done⟩
        simp [calculated,missing,call']
      | false =>
        obtain ⟨vec,v,z,w,clock,r',saved,support,record,ok⟩ :=
          fact_vote run aligned ready closed width atA valid fit yes count less missing b
        by_cases enough : r'.grounded >= 2#usize
        · refine ⟨z,w,clock,r',?_,fun still => ?_⟩
          · have two : 2 ≤ r'.grounded.val := by simpa [UScalar.le_equiv] using enough
            simp [calculated,missing,saved,support,record,two]
          have two : 2 ≤ r'.grounded.val := by simpa [UScalar.le_equiv] using enough
          exact ⟨(ok still).1,ambiguous distinct total (ok still).2 rest two⟩
        have below : r'.grounded.val < 2 := by simpa [UScalar.le_equiv] using enough
        by_cases still : clock.failure = none
        · obtain ⟨g',s',endAt,finalRule,call',done⟩ :=
            ih _ decrease (ok still).1 next rest (ok still).2 below clock rfl
          refine ⟨g',s',endAt,finalRule,?_,done⟩
          simp [calculated,missing,saved,support,record,Nat.not_le.mpr below,call']
        obtain ⟨endAt,stopped,same⟩ := stuck (g := z) (s := w) next still env sys r'
        refine ⟨z,w,endAt,r',?_,fun clear => False.elim (still (same.symm.trans clear))⟩
        simp [calculated,missing,saved,support,record,Nat.not_le.mpr below,stopped]

end RustM4.Support
