import Proofs.M4.Verdicts

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {d : Domain} {o : Outlook} {env : scope.Scopes} {sys : signature.System}
variable {g : graph.Graph} {s : Reading} {t : Frontier} {b : Assignment}
variable {xs : SearchSpace} {prior : List Nat} {input : Grade}

/- The inner search considers every unrefuted reduction until an
unsupported one is found. Unknowns persist until then. -/
set_option maxHeartbeats 1300000 in
theorem support_loop (run : Computes o d env sys) (check : Checked o d.links.val)
    (start : o.ready g s) (closed : Complete b.values.val)
    (length : b.values.val.length = d.links.val.length)
    (marks : Marks b (KatLang.SignatureCompletion.classOf prior) 0 d.links.val)
    (batch : Batch (policy d o (some b)) d t xs) (clean : input ≠ .Unsupported) (m : budget.Meter) :
    ∃ answer h r clock,
      signature.search.Domain.support_loop t d g env sys s m b input = .ok (answer,h,r,clock) ∧
      (clock.failure = none → o.ready h r ∧
        Verdict (compatible (KeepsSupport d.links.val o.meaning b) xs)
          (grade d.links.val o.meaning prior) input answer) := by
  have main := prepare (prior := some b) run (by
    intro a eq
    cases Option.some.inj eq
    exact ⟨length,closed⟩)
  generalize eq : mass xs = cost
  induction cost using Nat.strongRecOn generalizing xs g s t m input with
  | ind cost ih =>
    obtain ⟨ans,h,r,clock,u,call,final⟩ := scan main start batch m
    rw [signature.search.Domain.support_loop,call,bind_ok]
    cases ans with
    | none =>
      refine ⟨input,h,r,clock,rfl,fun ok => ?_⟩
      obtain ⟨ready,ys,_,coverage,_⟩ := final.2 ok
      exact ⟨ready,.finish coverage clean⟩
    | some a =>
      have good : clock.failure = none := by
        by_contra error
        cases final.1 error
      obtain ⟨ready,ys,next,coverage,computed⟩ := final.2 good
      obtain ⟨complete,len,less⟩ := coverage.emitted _ rfl
      obtain ⟨tag,counter,seen⟩ := label check run.distinct marks complete len (computed _ rfl)
        (links := alloc.vec.Vec.deref d.links) (by simp)
      simp [counter]
      cases tag with
      | Unsupported => exact ⟨_,h,r,clock,rfl,fun _ => ⟨ready,.refusal coverage seen⟩⟩
      | Grounded =>
        obtain ⟨x,g',s',m',found,after⟩ := ih _ (less.trans_eq eq) ready next clean clock rfl
        exact ⟨_,_,_,_,found,fun ok => ⟨(after ok).1,.pass coverage seen (after ok).2⟩⟩
      | Undetermined =>
        obtain ⟨x,g',s',m',found,after⟩ := ih _ (less.trans_eq eq) ready next (input := .Undetermined) (by simp) clock rfl
        exact ⟨_,_,_,_,found,fun ok => ⟨(after ok).1,.uncertain coverage seen (after ok).2⟩⟩

theorem support (run : Computes o d env sys) (check : Checked o d.links.val)
    (start : o.ready g s) (closed : Complete b.values.val)
    (length : b.values.val.length = d.links.val.length)
    (read : belongs d.links.val b prior) (m : budget.Meter) :
    ∃ answer h r clock, signature.search.Domain.support d g env sys s m b = .ok (answer,h,r,clock) ∧
      (clock.failure = none → o.ready h r ∧
        Verdict (fun v => KeepsSupport d.links.val o.meaning b v ∧ Within b.values.val v)
          (grade d.links.val o.meaning prior) .Grounded answer) := by
  obtain ⟨a,reduce,width,all⟩ := reduced b
  obtain ⟨t,setup,stack⟩ := batch_start (d := d) (policy d o (some b))
    (a := a) (fun v h => (all v).mp h) (width.trans length)
  obtain ⟨answer,h,r,clock,call,done⟩ := support_loop run check start closed length
    (marked_original closed length read) stack (input := .Grounded) (by simp) m
  refine ⟨answer,h,r,clock,?_,fun ok => ?_⟩
  · have created : signature.search.Frontier.new a (some b) = .ok t := setup
    simp [signature.search.Domain.support,reduce,copied,created,call]
  have domain : compatible (KeepsSupport d.links.val o.meaning b) [a] =
      (fun v => KeepsSupport d.links.val o.meaning b v ∧ Within b.values.val v) := by
    funext v
    simp [compatible,Contains,all]
  simpa [domain] using done ok

end RustM4.Support
