import Proofs.M4.SourceScheduleMembers
import Proofs.M4.SourceScheduleMarkers

/-! Address requirements for alias successors. The structural member
of a dot and the lexical name at a bare read use different fields of
the reference table. Grace reads the resolution of the inner node. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel «structure»

def Names (g : graph.Graph) (f : Facts) (r : Reference) : Prop :=
  ∀ k, Roles.selected r.resolution = some k → Located g f k

def Identifies (g : graph.Graph) (f : Facts) (r : Reference) (e : graph.Expression) : Prop :=
  match e.term with
  | .Dot .. => ∀ k, r.route = .Declared k → Located g f k
  | _ => Names g f r

structure SuccessorRow (g : graph.Graph) (f : Facts) (e : graph.Expression)
    (r : Reference) : Prop where
  names : Identifies g f r e
  nested : ∀ j a b, e.term = .Grace j a b →
    ∃ v, f.references.val[j.val]? = some v ∧ Names g f v
  block : ∀ i, e.term = .Block i → i.val < f.summaries.val.length

variable {g : graph.Graph} {f : Facts} {r : Reference}

private theorem identified (safe : Names g f r) :
    ∃ o, (Aeneas.Std.bind (Resolution.member r.resolution) fun v =>
      match v with
      | none => Result.ok none
      | some k => Aeneas.Std.bind (graph.Graph.property g k) fun p =>
        Result.ok (some p.body)) = .ok o ∧
        ∀ j, o = some j → j.val < f.summaries.val.length := by
  have pick : Resolution.member r.resolution = .ok (Roles.selected r.resolution) := by
    cases r.resolution <;> rfl
  rw [pick,bind_ok]
  cases hit : Roles.selected r.resolution with
  | none => exact ⟨none,rfl,by simp⟩
  | some k =>
    obtain ⟨p,read,size⟩ := safe k hit
    simp only [(Admit.property_iff g k p).mpr read,bind_ok]
    exact ⟨some p.body,rfl,by simpa using size⟩

theorem known_read {n : graph.Node} {e : graph.Expression}
    (read : graph.Graph.expr g n = .ok e) (entry : f.references.val[n.val]? = some r)
    (safe : SuccessorRow g f e r) :
    ∃ o, Facts.known f g n = .ok o ∧
      ∀ j, o = some j → j.val < f.summaries.val.length := by
  rw [Facts.known,Roles.reference entry,bind_ok,read,bind_ok]
  have names := safe.names
  unfold Identifies at names
  cases eq : e.term <;> try exact ⟨none,rfl,by simp⟩
  case Read =>
    rw [eq] at names
    exact identified (r := r) names
  case Grace j a b =>
    obtain ⟨v,atJ,pick⟩ := safe.nested j a b eq
    simp only [Roles.reference atJ,bind_ok]
    exact identified pick
  case Block i => exact ⟨some i,rfl,by simpa using safe.block i eq⟩
  case Dot _ _ _ args _ =>
    rw [eq] at names
    cases args
    case some => exact ⟨none,rfl,by simp⟩
    cases way : r.route <;> try exact ⟨none,rfl,by simp⟩
    case Declared k =>
      obtain ⟨p,stored,size⟩ := names k way
      simp only [(Admit.property_iff g k p).mpr stored,bind_ok]
      exact ⟨some p.body,rfl,by simpa using size⟩

end RustM4.Configured.Schedule
