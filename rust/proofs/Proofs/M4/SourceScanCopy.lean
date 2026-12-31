import Proofs.M4.SourceJoinHistory
import Proofs.M4.SourceAcceptedCopy

/-! The selected program supplies the surviving declarations. The
submitted copy supplies the comparison classes before filtering.
Body handles beyond the original arena cannot be subject to a copy. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

def ArmScan (ready : Analysis) (body : graph.Instance) :=
  ∃ l, ready.scopes.levels.val[body.val]? = some l ∧
    match l.ingress with
    | some (.Arm family index) =>
      ∃ b, ready.program.bodies.val[family.val]? = some b ∧
        ∀ arm, b.arms.val[index.val]? = some arm →
          ∃ s, admission.order.declarations ready.program (.Body arm.body) = .ok s
    | _ => True

theorem ArmScan.reads {ready : Analysis} {body : graph.Instance}
    (scan : ArmScan ready body) : ∃ xs, SurvivorReads ready body xs := by
  obtain ⟨l,get,required⟩ := scan
  cases ingress : l.ingress with
  | none => exact ⟨[],l,get,by simp [ingress]⟩
  | some how =>
    cases how with
    | Arm family index =>
      simp only [ingress] at required
      obtain ⟨b,read,required⟩ := required
      cases arm : b.arms.val[index.val]? with
      | none =>
        refine ⟨[],l,get,?_⟩
        simp only [ingress]
        exact ⟨b,read,by simp [arm]⟩
      | some v =>
        obtain ⟨s,call⟩ := required v arm
        refine ⟨s.before.val,l,get,?_⟩
        simp only [ingress]
        refine ⟨b,read,?_⟩
        simp only [arm]
        refine ⟨s,call,rfl,?_⟩
        intro i hit
        obtain ⟨x,seen,_⟩ := source_join_reads call i hit
        exact ⟨x,seen⟩
    | _ => exact ⟨[],l,get,by simp [ingress]⟩

def CopyClasses (a : Analysis) (host : admission.joining.Submitted) (body : graph.Instance) :=
  ∀ root, a.root = some root → ∀ prior,
    admission.order.declarations host.program (.Body root) = .ok prior →
    ∀ x, host.program.bodies.val[body.val]? = some x → x.pending = true →
      let h := shown host.program body x
      ∃ s filled, admission.order.declarations h (.Body body) = .ok s ∧
        admission.declarations.Tracker.add_loop0
          ⟨alloc.vec.Vec.deref s.after,0⟩ host.compared h empty_access = .ok filled ∧
        Ownership.Aligned filled.exact.table ∧
        ∀ j ∈ prior.before.val ++ s.before.val, ∃ o, Written.Stored h filled.exact j o

theorem CopyClasses.pending {a : Analysis} {host : admission.joining.Submitted}
    {body : graph.Instance} (classes : CopyClasses a host body) (prior : InitialCopy a host)
    (ready : graph.Graph) (xs : List graph.Instance) :
    PendingCopy ready xs host.program host.compared body := by
  apply pending_comparison prior.room
  obtain ⟨_,root,_,_,order,entry,_,new,scan,add⟩ := prior
  intro x hit flag
  obtain ⟨s,filled,run,pass,valid,contents⟩ := classes root entry order scan x hit flag
  obtain ⟨ok,seen,old,first⟩ := first_seen hit new add
    (fun j mem => contents j (List.mem_append_left _ mem))
  exact ⟨s,run,filled,seen,pass,valid,
    fun j mem => contents j (List.mem_append_right _ mem),old,ok,first⟩

def ScanCopy (a ready : Analysis) (body : graph.Instance) :=
  body.val < a.program.bodies.val.length →
    ArmScan ready body ∧
    ∀ changes host, admission.joining.submit a changes = .ok host → host.result = .Admitted →
      InitialCopy a host → CopyClasses a host body

theorem ScanCopy.progress {a ready : Analysis} {body : graph.Instance}
    (scans : ScanCopy a ready body) (admitted : a.admission = some .Admitted)
    (origin : Option graph.Site) : CopyProgress a ready body origin := by
  intro changes host submit accepted small
  have prior := initial_copy admitted submit accepted
  rw [prior.1,UScalar.lt_equiv] at small
  obtain ⟨arm,stored⟩ := scans (by simpa using small)
  obtain ⟨xs,read⟩ := arm.reads
  have classes := stored changes host submit accepted prior
  exact ⟨xs,read,fun _ found => checked_copy found (classes.pending prior _ _) origin⟩

end RustM4.Clauses

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM3.Projection

theorem arm_progress_of_scans
    (select : ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
      ¬Loading.Over t (some table) → ∀ a,
        with_modules t cap profile ops policy (some table) = .ok a →
        a.admission = some .Admitted → a.modules.published = true → Admissible a →
        ∀ body r, Clauses.EnteredArm a body r →
          ∃ b, materialization.select a r table = .ok b ∧
            (b.admission = some .Admitted → Clauses.ScanCopy a b body)) :
    ArmProgress := by
  apply arm_progress_of_copies
  intro t cap profile ops policy table fit within a run passed published ready body r entered
  obtain ⟨b,call,scans⟩ :=
    select t cap profile ops policy table fit within a run passed published ready body r entered
  exact ⟨b,call,fun given => (scans given).progress passed r.«import»⟩

end RustM4.Configured
