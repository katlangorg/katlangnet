import Proofs.M4.SourceScanLabels
import Proofs.M4.SourceJoinPost
import Proofs.M4.SourceJoinChildren

/-! The selected scan and its postorder pass still have to return.
All alignment and class facts needed by the preorder pass then follow
from the actual visits in the two scans. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

theorem listed_scan {g : graph.Graph} {root : preflight.Part} {s : admission.order.Order}
    (scan : admission.order.declarations g root = .ok s) : ListedScan g s := by
  intro i hit
  obtain ⟨after,read⟩ := source_join_post scan i hit
  exact ⟨source_join_children scan _ after,after,read⟩

def Scanned (host : admission.joining.Submitted) (body : graph.Instance) :=
  ∀ x, host.program.bodies.val[body.val]? = some x → x.pending = true →
    let h := shown host.program body x
    ∃ s filled, admission.order.declarations h (.Body body) = .ok s ∧
      admission.declarations.Tracker.add_loop0
        ⟨alloc.vec.Vec.deref s.after,0⟩ host.compared h empty_access = .ok filled

theorem Scanned.classes {a : Analysis} {host : admission.joining.Submitted}
    {body : graph.Instance} (scanned : Scanned host body) (prior : InitialCopy a host) :
    CopyClasses a host body := by
  obtain ⟨_,i,g,t,s,entry,_,new,run,add⟩ := prior
  intro root atRoot order scan x read pending
  cases Option.some.inj (entry.symm.trans atRoot)
  cases Result.ok_injective (run.symm.trans scan)
  obtain ⟨next,filled,later,pass⟩ := scanned x read pending
  have before := listed_scan run
  obtain ⟨ok,old⟩ := before.initial new add
  obtain ⟨aligned,step,fresh⟩ := (listed_scan later).labels ok pass
  refine ⟨next,filled,later,pass,aligned,?_⟩
  intro j seen
  rcases List.mem_append.mp seen with here | here
  · obtain ⟨_,_,_,get,active,_⟩ := before j here
    obtain ⟨o,record⟩ := old j here
    exact ⟨o,retain_stored step read pending get active record⟩
  exact fresh j here

def Passes (a ready : Analysis) (body : graph.Instance) :=
  body.val < a.program.bodies.val.length →
    ArmScan ready body ∧
    ∀ changes host, admission.joining.submit a changes = .ok host → host.result = .Admitted →
      Scanned host body

theorem Passes.scans {a ready : Analysis} {body : graph.Instance} (passes : Passes a ready body) :
    ScanCopy a ready body := by
  intro small
  obtain ⟨arm,submitted⟩ := passes small
  exact ⟨arm,fun changes host run ok prior => (submitted changes host run ok).classes prior⟩

end RustM4.Clauses

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM3.Projection

theorem arm_progress_of_passes
    (select : ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
      ¬Loading.Over t (some table) → ∀ a,
        with_modules t cap profile ops policy (some table) = .ok a →
        a.admission = some .Admitted → a.modules.published = true → Admissible a →
        ∀ body r, Clauses.EnteredArm a body r →
          ∃ b, materialization.select a r table = .ok b ∧
            (b.admission = some .Admitted → Clauses.Passes a b body)) :
    ArmProgress := by
  apply arm_progress_of_scans
  intro t cap profile ops policy table fit within a run passed published ready body r entered
  obtain ⟨b,call,scans⟩ :=
    select t cap profile ops policy table fit within a run passed published ready body r entered
  exact ⟨b,call,fun given => (scans given).scans⟩

end RustM4.Configured
