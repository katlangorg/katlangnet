import Proofs.M4.SourceBalancedJobs
import Proofs.M4.SourceCopyCatalog

/-! Source progress at the two clause views. The stored handle need
not denote the selected copy. Only a handle in the original arena
can cause a comparison against host edits. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM3.Projection Clauses SourceAdmission
  SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion

def Views (a b : Analysis) (i : graph.Instance) : Prop :=
  i.val < a.program.bodies.val.length →
    b.program.levels.val = [] ∧
    (∃ l, b.scopes.levels.val[i.val]? = some l ∧
      ∀ j k, l.ingress = some (.Arm j k) →
        ∃ x, b.program.bodies.val[j.val]? = some x ∧ x.kind = .Family ∧ Subtree b.program j) ∧
    ∀ edits host, admission.joining.submit a edits = .ok host → host.result = .Admitted →
      ∀ x, host.program.bodies.val[i.val]? = some x → x.pending = true → Subtree host.program i

def Selections : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ a,
      with_modules t cap profile ops policy (some table) = .ok a →
      a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
      Admissible a → ∀ i r, EnteredArm a i r →
        ∃ b, materialization.select a r table = .ok b ∧ (b.admission = some .Admitted → Views a b i)

theorem progress_of_documents (examples : Supports) (work : ScheduledRoots)
    (clean : Documents) (blocked : BlockedDocuments)
    (live : LiveDeclarations) (select : Selections) : Completion.SourceProgress := by
  refine (Expansion.progress clean blocked live).mpr ⟨examples,work,root_arms.mp ?_⟩
  apply arm_progress_of_passes
  intro t cap profile ops policy table fit legal a run admitted published eligible body r entered
  have root : a.document.root ≠ none := by
    intro absent
    have no := (Idle.no_requests fit run absent body table).1
    have someRequest := (requested_iff run).mpr ⟨admitted,entered⟩
    rw [no] at someRequest
    cases Result.ok_injective someRequest
  obtain ⟨b,call,views⟩ := select _ _ _ _ _ _ fit legal _ run root admitted published eligible
    body r entered
  refine ⟨b,call,?_⟩
  intro yes small
  obtain ⟨empty,⟨_,level,family⟩,scope⟩ := views yes small
  have room := source_comparison_room clean.single live fit legal run admitted eligible
  exact ⟨arm_scan empty level family,fun edits host submitted pass =>
    scanned_copy admitted submitted pass (Access.Placement.published_owners run admitted).1
      room (scope edits host submitted pass)⟩
theorem progress_of_views (examples : Supports) (work : ScheduledRoots)
    (raw : ∀ t cap profile d, parser.parse t cap profile = .ok d →
      ∀ b, d.root = some b → Incoming.LiveUses d b)
    (live : LiveDeclarations)
    (select : Selections) : Completion.SourceProgress := by
  have all t cap profile d (read : parser.parse t cap profile = .ok d)
      b (root : d.root = some b) :=
    Incoming.balanced read root (raw t cap profile d read b root)
  have clean : Documents := fun t cap profile d read _ => all t cap profile d read
  have blocked : BlockedDocuments := fun t cap profile d read _ => all t cap profile d read
  exact progress_of_documents examples work clean blocked live select

end RustM4.Configured
