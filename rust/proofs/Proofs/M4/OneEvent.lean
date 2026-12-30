import Relations.M4.Events
import Proofs.M4.EnrollLevel
import Proofs.M4.ChildTask
import Proofs.M4.ScopeVisit

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {w : Work} {ts : Jobs} {x : scope.Task}

/-- Reusing a signature is a no-op on the binder index. Keep this
additional fact alongside the original event relation. -/
def Reuses (s : scope.Scopes) (t : scope.Scopes) : scope.Task → Prop
  | .Enter e => s.indexed.val[e.signature.val]? = some true → t.captures = s.captures
  | _ => True

theorem event_once (safe : Permitted g p s ts x) (tables : Tables s)
    (directory : Directory g s) (stack : Stack w ts) :
    ∃ t z us, Reuses s t x ∧ scope.Builder.step ⟨s,w,p⟩ g x = .ok ⟨t,z,p⟩ ∧ Tables t ∧
      Directory g t ∧ Stack z us ∧ Event g p s ts x t us := by
  cases safe with
  | shared seen taken =>
    exact ⟨s,w,ts,fun _ => rfl,shared g p w _ seen taken,tables,directory,stack,.shared seen taken⟩
  | openLevel slot placed =>
    obtain ⟨t,z,jobs,kept,run,tabs,spec,work⟩ := enroll_once p slot tables directory stack
    exact ⟨t,z,_,kept,run,tabs,spec.directory,work,.openLevel slot placed spec⟩
  | present r seen =>
    exact ⟨s,w,ts,trivial,revisited p w g r seen,tables,directory,stack,.present r seen⟩
  | occurrence read openSite here bound room space =>
    obtain ⟨z,v,run,added,work⟩ := visit read openSite here bound stack room space
    refine ⟨_,z,_,trivial,run,?_,directory,work,.occurrence read openSite here bound ?_⟩
    · exact ⟨tables.properties,tables.binders,tables.promotions⟩
    · exact ⟨⟨v,added,RustM3.write_val ..⟩,RustM3.write_val ..,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | childrenAt r i read order space room =>
    obtain ⟨z,o,run,step,work,advance⟩ := child_step s p read order stack r i space room
    refine ⟨s,z,_,trivial,run,tables,directory,work,?_⟩
    cases o with
    | none => exact .last r i read order step.symm
    | some child =>
      obtain ⟨x,pos⟩ := child
      exact .child r i _ read order step.symm (advance (by simp))

theorem one_event (safe : Permitted g p s ts x) (tables : Tables s)
    (directory : Directory g s) (stack : Stack w ts) :
    ∃ t z us, scope.Builder.step ⟨s,w,p⟩ g x = .ok ⟨t,z,p⟩ ∧ Tables t ∧
      Directory g t ∧ Stack z us ∧ Event g p s ts x t us := by
  obtain ⟨t,z,us,_,done⟩ := event_once safe tables directory stack
  exact ⟨t,z,us,done⟩

end RustM4.Ownership
