import Proofs.M4.DottedSubmission
import Proofs.M4.DottedAdmissionDecision
import Proofs.M4.DottedAdmissionBounds
import Proofs.M4.DottedAdmissionLoop

/-! Admission of both dotted request families on the actual validation
trace. The vertex order for the charges and the topological order for
region construction are permutations of one another. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural Ownership ParentGraph

namespace DottedAdmission

private theorem from_trace {z : Size} {block : Bool} {s : host.Submission} {e : host.Entry}
    {v : admission.Verdict} {st : admission.order.Order} (checked : Checked z block s e v st) :
    v = .Admitted := by
  obtain ⟨d,table,here⟩ := checked.graph
  have chart := checked.graphInfo
  have start : normal (Admit.start e) ∧ need z (Admit.start e) ≤ 300 := by
    have root := checked.root
    cases e with
    | Algorithm i =>
      refine ⟨trivial,?_⟩
      change z.height i.val ≤ 300
      rw [root.2]
      exact z.topHeight.trans (by decide)
    | Expression i =>
      refine ⟨trivial,?_⟩
      change need z (.Expr i) ≤ 300
      rw [need,root.2]
      simp [Size.terms]
  obtain ⟨st',go,seq,sv⟩ := Admit.Walk.survey table here
  cases Result.ok_injective (go.symm.trans checked.order)
  obtain ⟨xs,tour,one,_⟩ := seq.visit
  have perm := seq.same xs tour
  have dup := perm.nodup_iff.mp one
  have nodes := surveyed_nodes table here sv
  classical
  let keep := fun i => decide (Listed s.arena d (Admit.start e) i)
  have marks : ∀ i, keep i = true ↔ Entry st.active i 0#usize () := by
    intro i
    rw [sv.listed]
    simp [keep]
  obtain ⟨_,clock,c0,R,m,ch0,h0,a0,b0,t,out,_,_,fresh,regions,chains,heads,stack,pushed,
    loop,initial,paid,_,verdict,_⟩ := checked.trace
  have cost := region_cost chart table sv here dup regions
  have fuel := cost _ _ (allowance chart table dup nodes initial)
  obtain ⟨R',m',build,_,recorded⟩ := Regions.build table sv nodes dup clock
  cases Result.ok_injective (regions.symm.trans build)
  have world : World s.arena d (Admit.start e) st keep R s.arena.names.words.val.length :=
    ⟨table,here,sv,marks,checked.stock,recorded.storage,
      fun q hit _ => recorded.exactly fuel.clean ((sv.reached q).mpr hit),
      Regions.reach table sv marks recorded fuel.clean⟩
  have ready : Ready z block s d (Admit.start e) st keep R s.arena.names.words.val.length :=
    ⟨chart,world,screen_of_run regions,start⟩
  obtain ⟨c,make',memo,unseen⟩ := Memo.fresh m
  obtain ⟨ch,make,contexts,slots,aligned,len,blank'⟩ := blank
  obtain ⟨h,new,kept⟩ := Kept.fresh s.arena
  obtain ⟨a,init,empty⟩ := Stack.fresh Job
  obtain ⟨b,push,tasks⟩ := Stack.push empty (.Enter ⟨Admit.start e,0#usize,none,0#usize⟩ : Job)
    (by have := RustM2.room; simp; omega)
  cases Result.ok_injective (make'.symm.trans fresh)
  cases Result.ok_injective (make.symm.trans chains)
  cases Result.ok_injective (new.symm.trans heads)
  cases Result.ok_injective (init.symm.trans stack)
  cases Result.ok_injective (push.symm.trans pushed)
  have known : Known s.arena keep ch0.slots.val ch0.known [] := by
    refine ⟨⟨aligned,?_,by simp,?_⟩,by simp⟩
    · simp [len]
    · intro i k u
      constructor
      · intro hit
        exact (blank' i k hit).elim
      · simp
  let u : Validation := ⟨c0,R,ch0,h0,m,none,b0⟩
  have live : Live s.arena keep R u :=
    ⟨contexts,by simp [u,slots],⟨[],known,by simp⟩,⟨[],kept⟩,memo,rfl,rfl,fuel.clean,paid⟩
  have same : links d xs = links d st.after.val := (perm.flatMap_right _).length_eq
  obtain ⟨last,run,ok⟩ := finish ready tour live unseen tasks (by
    rw [same,perm.length_eq]
    exact fuel)
  cases Result.ok_injective (loop.symm.trans run)
  simpa [answer,ok] using verdict.symm

end DottedAdmission

theorem dotted_family_admitted : FamilyAnswers := by
  intro count depth uses block domain qs e ids s g a v pairs start calls run
  obtain ⟨_,_,_,trace⟩ := DottedAdmission.family_checked domain pairs start calls run
  exact DottedAdmission.from_trace trace

end RustM4.HostRules
