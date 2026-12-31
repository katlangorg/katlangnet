import Proofs.M4.SourceJoinEdges
import Proofs.M4.Assigned
import Proofs.M4.SourceScanCopy

/-! Recover written occurrences using only classes assigned by the
postorder pass. Body children need no such guarantee here. A family
reads its own branch class and an alias reads its target expression. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Structural Written Written.Keys

variable {g : graph.Graph} {xs : List Part} {i j : graph.Instance}
  {a b : graph.Algorithm} {s t : admission.written.Shapes}

def LabelsAt (g : graph.Graph) (s : admission.written.Shapes) (xs : List Part) :=
  ∀ p ∈ xs, (∀ n, p ≠ .Head n) → AvailablePart g s p

private theorem reading (done : Finished g xs (.Body i)) (marks : LabelsAt g s xs)
    (read : g.bodies.val[i.val]? = some a)
    (logged : AvailablePart g s (.Body i)) (eligible : ∀ k, a.kind ≠ .Native k) :
    ∃ f, Reading s i a f := by
  have user : (a.kind = .Inferred ∨ a.kind = .Written ∨ a.kind = .Branch) →
      ∃ f, Reading s i a f := by
    intro kind
    have ordinary : a.kind ≠ .Family := by rcases kind with h|h|h <;> simp [h]
    have rows := done.field read ordinary (e := bare (.Rows a.output false))
      (by rcases kind with h|h|h <;> simp [payload,h]) fun _ => nofun
    have patterns := done.field read ordinary (e := bare (.Patterns a.parameters))
      (by rcases kind with h|h|h <;> simp [payload,h]) fun _ => nofun
    obtain ⟨_,out⟩ := marks (.Rows a.output false) rows fun _ => nofun
    obtain ⟨_,params⟩ := marks (.Patterns a.parameters) patterns fun _ => nofun
    exact ⟨_,.user kind params out⟩
  cases kind : a.kind with
  | Inferred => exact user (.inl kind)
  | Written => exact user (.inr (.inl kind))
  | Branch => exact user (.inr (.inr kind))
  | Native k => exact (eligible k kind).elim
  | Family =>
    obtain ⟨_,branch⟩ := logged.2 a read kind
    exact ⟨_,.family kind branch⟩
  | Alias n flag runtime =>
    have target := done.field read (by simp [kind]) (e := rowEdge n)
      (by simp [payload,kind]) fun _ => nofun
    obtain ⟨_,term⟩ := marks (.Expr n) target fun _ => nofun
    exact ⟨_,.link kind term⟩

theorem LabelsAt.stored (marks : LabelsAt g s xs)
    (done : Finished g xs (.Body i)) (inside : preflight.Part.Body i ∈ xs)
    (read : g.bodies.val[i.val]? = some a) (eligible : ∀ k, a.kind ≠ .Native k) :
    ∃ o, Stored g s i o := by
  have body := marks (.Body i) inside fun _ => nofun
  obtain ⟨m,properties⟩ := body.1
  obtain ⟨k,opens⟩ := marks (.Rows a.opens false) (done.opens read) fun _ => nofun
  obtain ⟨f,form⟩ := reading done marks read body eligible
  exact ⟨⟨i,a.identity,m,k,f⟩,rfl,a,read,rfl,properties,opens,form⟩

private theorem keep (step : Includes s t) {f} (old : Reading s i a f) :
    Reading t i a f := by
  cases old with
  | user h p r => exact .user h (step _ _ _ p) (step _ _ _ r)
  | family h b => exact .family h (step _ _ _ b)
  | link h l => exact .link h (step _ _ _ l)

theorem retain_stored (step : Includes s t) (pending : g.bodies.val[j.val]? = some b)
    (waits : b.pending = true) (prior : g.bodies.val[i.val]? = some a)
    (active : a.pending = false) {o} (old : Stored g s i o) :
    Stored (shown g j b) t i o := by
  obtain ⟨same,x,get,idn,members,opens,form⟩ := old
  have different : j.val ≠ i.val := by
    intro eq
    rw [eq,prior] at pending
    cases Option.some.inj pending
    simp [active] at waits
  exact ⟨same,x,by rw [shown,RustM3.write_val,List.getElem?_set_ne different]; exact get,
    idn,step _ _ _ members,step _ _ _ opens,keep step form⟩

end RustM4.Clauses
