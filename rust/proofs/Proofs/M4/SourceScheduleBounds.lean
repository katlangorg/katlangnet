import Proofs.M4.SourceScheduleArena
import Proofs.M4.SourceVerdictNames
import Proofs.M4.PassedEntry
import Proofs.M4.SourceScheduleBlock

/-! One set of pre-admission bounds for the totality and verdict proofs.
The admission result is used only to recover the call that occurred,
never to justify capacity for calling it. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Host.Storage SourceAdmission SourceBranches
  SourceImage.PropertyOwners RustM3.Projection

/-- Production of storage evidence after classification, before the
root expression is appended. -/
def Arenas : Prop :=
  ∀ l, Input l → ∀ a, passes l = .ok a → Eligible a →
    a.root ≠ none → Arena a.program

variable {l : Loaded} {a : Analysis} {id : graph.Instance}

theorem wrapper_space (actions : Expansion.ParserJobs.Actions)
    (data : Arenas) (input : Input l) (pass : passes l = .ok a)
    (ok : Eligible a) (root : a.root = some id) (ns : alloc.vec.Vec graph.Expression)
    (eq : ns.val = a.program.nodes.val ++ [⟨.Block id,none,none⟩]) :
    let h := {a.program with nodes := ns}
    Remaining h ∧ Written.Keys.Room h Clauses.empty_access ∧
    2 * cells h + 2 ≤ Usize.max ∧ Admit.Walk.total h ≤ Usize.max := by
  have stable := Access.Placement.checked pass ok
  have ready := data l input a pass ok (by simp [root])
  obtain ⟨count,arms,limit⟩ := census actions input stable
  obtain ⟨_,_,_,_,_,_,_,_,_,_,read,_,load,image,_⟩ := input
  obtain ⟨_,_,_,slot⟩ := image.position read ((Applied.join pass ok).root.symm.trans root)
  have inside : id.val < a.program.bodies.val.length := by
    rw [stable.fixed.length]
    exact (List.getElem?_eq_some_iff.mp slot).choose
  have listed := stable.listed (acquired load)
  have once := Clauses.SourceFields.distinct load stable
  obtain ⟨rest,keys,parts⟩ := ready.wrap listed once arms limit inside eq
  exact ⟨rest,keys,parts,count.le.trans a.program.members.property⟩

theorem admission_space (actions : Expansion.ParserJobs.Actions)
    (data : Arenas) : AdmissionSpace := by
  intro l input a pass ok id root
  have size := (data l input a pass ok (by simp [root])).size
  unfold cells at size
  refine ⟨by omega,?_⟩
  intro ns eq
  obtain ⟨rest,keys,parts,_⟩ := wrapper_space actions data input pass ok root ns eq
  exact ⟨rest,keys,by omega⟩

theorem published_bounds (actions : Expansion.ParserJobs.Actions) (data : Arenas)
    {t cap profile ops policy inputs v} (fit : CallerTables.Fits ops inputs)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) :
    Remaining a.program ∧ 2 * cells a.program + 2 ≤ Usize.max ∧
      Admit.Walk.total a.program ≤ Usize.max := by
  obtain ⟨_,j,x,b,_,_,doc,load,pass,ok,_,root,_,_,_,check⟩ := Access.source_entry call verdict
  have legal : ¬Loading.Over t inputs := by
    intro over
    have no := (Route.refused_root call over).stopped
    rw [verdict] at no
    contradiction
  obtain ⟨read,_,_,admissionAt⟩ := Route.entry call legal
  have entered := passed_entry read legal load call
    (admissionAt.mp (by simp [verdict])).1.2.2.2.2.2.1
  obtain ⟨clean,blocked,live⟩ := actions.documents
  obtain ⟨image,edges⟩ :=
    (Expansion.start clean blocked live).addresses read fit legal (by simp [doc]) load
  have input : Input x :=
    ⟨t,cap,profile,ops,policy,inputs,a.document,j,fit,legal,read,doc,load,image,edges,entered⟩
  obtain ⟨_,_,_,_,_,frame,_⟩ := wrapped check (Access.Placement.published_owners call verdict).1
  have eq := (Access.admission_gate check).1
  obtain ⟨rest,_,parts,total⟩ := wrapper_space actions data input pass ok root a.program.nodes eq
  rw [frame]
  exact ⟨rest,parts,total⟩

theorem verdict (total : Total) (actions : Expansion.ParserJobs.Actions)
    (data : Arenas) : Completion.SourceVerdict := by
  apply coverage_from_addresses total actions
  intro t cap profile ops policy inputs fit a call id v _ _ actual i acc _
  obtain ⟨rest,parts,volume⟩ := published_bounds actions data fit call actual
  exact ⟨rest,fun _ => ⟨parts,volume⟩⟩

end RustM4.Configured.Schedule
