import Proofs.M4.Visibility
import Proofs.M4.RebasedNodes

/-! Join the solved graph to the entry at the consumer's member handle.
A withheld value and a visible empty requirement list are distinct. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {l : Loaded} {a : Analysis} {d : Network} {s : scope.Scopes} {g : graph.Graph}
variable {m : graph.Member} {p : graph.Property} {r : scope.Level} {e : exposure.Exposure}

def deferred (s : scope.Scopes) (r : scope.Level) : Bool :=
  !s.regions.val.isEmpty && r.region != 0#usize

theorem pending (flags : Flags s g e) (elem : g.members.val[m.val]? = some p)
    (level : s.levels.val[p.owner.val]? = some r) :
    e.provisional.val[m.val]? = some true ↔ deferred s r = true := by
  by_cases nil : s.regions.val = []
  · simp [Flags,nil] at flags
    simp [flags,deferred,nil]
  simp only [Flags,nil,ite_false] at flags
  obtain ⟨_,stored,x,lookup,rfl⟩ := Lowering.pairAt flags m.val p elem
  rw [level] at lookup
  cases Option.some.inj lookup
  simp [deferred,nil,stored]

def Seeded (l : Loaded) (a : Analysis) (d : Network) : Prop :=
  ∀ m new start, exposure.Flow.new a.program a.scopes m = .ok new →
    exposure.collect.Flow.collect new a.program a.scopes a.facts a.map l.root = .ok start →
    ∃ jobs, Frontier d start jobs

theorem disclosed (run : passes l = .ok a) (complete : a.exposure.complete = true)
    (valid : Routed d) (seed : Seeded l a d)
    (members : ∀ p ∈ a.program.members.val, p.owner.val < d.levels.links.val.length ∧
      p.body.val < d.ports.length)
    (elem : a.program.members.val[m.val]? = some p)
    (level : a.scopes.levels.val[p.owner.val]? = some r) :
    ∃ v, a.exposure.members.val[m.val]? = some v ∧ Classified d p v ∧
      exposure.Exposure.requirements a.exposure m =
        .ok (if deferred a.scopes r then none else some v) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,derivation,_⟩ := visible run
  obtain ⟨_,_,proof⟩ := derivation complete
  obtain ⟨new,start,final,created,collected,solved,classified,_,_,clock⟩ := proof.actual
  obtain ⟨_,prior⟩ := seed _ new start created collected
  obtain ⟨_,done,yes⟩ := solve_members valid prior a.program members
  cases Result.ok_injective (done.symm.trans solved)
  obtain ⟨_,_,answer,cert⟩ := yes (by rw [clock];exact proof.clear)
  cases Result.ok_injective (answer.symm.trans classified)
  obtain ⟨v,read,corresponds⟩ := Lowering.pairAt cert m.val p elem
  refine ⟨v,read,corresponds,?_⟩
  have hide := pending proof.flags elem level
  rw [requirements,complete,read]
  by_cases h : deferred a.scopes r = true
  · simp [h,hide.mpr h]
  simp [h,mt hide.mp h]

end RustM4.Access
