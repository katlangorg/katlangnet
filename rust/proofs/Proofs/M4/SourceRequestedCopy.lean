import Proofs.M4.SourceLiveCatalog
import Proofs.M4.SourceAcquiredFlags
import Proofs.M4.SourceRequiredVisit

/-! The selected arm is still waiting at the point where acquisition
returns. Obtain its catalog there and transport it across publication.
The stack and storage estimate is for the larger published graph. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel Access Access.Placement SourceImage.Discovery

theorem published_tables {t cap profile ops policy inputs a v l}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v)
    (load : acquire t a.document profile ops policy inputs = .ok l)
    (prior : ∀ b, passes l = .ok b → RustM3.Projection.Eligible b → Tables l.program b.program) :
    BodyLists l.program a.program ∧ Tables l.program a.program := by
  obtain ⟨_,_,_,_,_,_,_,read,pass,ok,_,_,_,_,_,check⟩ := source_entry call verdict
  cases Result.ok_injective (read.symm.trans load)
  obtain ⟨rows,links,nodes⟩ := prior _ pass ok
  obtain ⟨push,shape,_⟩ := admission_gate check
  refine ⟨?_,by rw [shape]; exact rows,by rw [shape]; exact links,nodes.trans ⟨_,push.symm⟩⟩
  have stable := checked pass ok
  rw [shape]
  exact ⟨stable.members,stable.fields⟩

def Funded (g h : graph.Graph) (i : graph.Instance) : Prop :=
  Configured.Absent.Readable g ∧ (∀ b ∈ g.bodies.val, Pool.SplitBody g b) ∧
  ReadFallbacks g ∧ ∃ rs xs, Balance rs xs ∧ (∀ r ∈ rs, Written g r) ∧
    i ∈ Pool.domain rs ∧
    Room h ((2 * (Pool.expressions g rs).length : Nat) + 5 * (Pool.domain rs).length +
      2 * ((Pool.domain rs).map (Pool.properties g)).sum + ((Pool.domain rs).map (Pool.arms g)).sum)

theorem Funded.copy {a b : Analysis} {g i} {r : materialization.Request}
    (funded : Funded g a.program i) (saved : Headers g (alloc.vec.Vec.deref a.deferred.text))
    (current : BodyLists g a.program) (tables : Tables g a.program) (body : r.item.body = i)
    (same : b.program = a.program) (deferred : b.deferred = a.deferred) :
    CopyReturns b (one_root r.item.body) := by
  obtain ⟨reads,shapes,valid,rs,xs,bal,written,member,space⟩ := funded
  let c := Pool.catalog bal written reads shapes valid saved
  refine Catalog.begin_copy (r := r) (c := c.transport current tables) ?_ ?_ same deferred
  · rw [body]
    exact member
  rw [Catalog.transport_space]
  exact space

end RustM4.Clauses.CopyWalk

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk SourceAdmission
  SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion

theorem requests_from_pools
    (ready : ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
      ¬Loading.Over t (some table) → ∀ a,
        with_modules t cap profile ops policy (some table) = .ok a →
        a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
        Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
          ∀ l, acquire t a.document profile ops policy (some table) = .ok l →
            ∀ v, l.program.bodies.val[i.val]? = some v → v.pending = true →
              Funded l.program a.program i ∧
              ∀ b, passes l = .ok b → Eligible b → CopyWalk.Tables l.program b.program)
    (visit : ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
      ¬Loading.Over t (some table) → ∀ a,
        with_modules t cap profile ops policy (some table) = .ok a →
        a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
        Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
          ∀ b, materialization.begin a r = .ok b →
            Origin a.document i b → b.program = a.program → b.modules = a.modules →
            b.deferred = a.deferred → b.facts = a.facts →
            Reporting.Summary b.reports [] [] a.document.diagnostics.capacity.val →
            Ownership.Aligned b.reports.imports → b.reports.imports.entries.val.length ≤ 4 →
              VisitRequest a b i r table) :
    RequestWork := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
    b start origin program modules deferred facts summary imports count
  obtain ⟨l,load,saved,v,get,wait⟩ := Headers.entered call admitted arm
  obtain ⟨funded,prior⟩ := ready _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm
    body fresh l load v get wait
  obtain ⟨current,tables⟩ := published_tables call admitted load prior
  refine ⟨funded.copy (r := r) saved current tables body program deferred,?_⟩
  exact after_required call admitted start program (visit _ _ _ _ _ _ fit legal _ call root
    admitted pub ok i r arm body fresh b start origin program modules deferred facts summary imports count)

end RustM4.Configured
