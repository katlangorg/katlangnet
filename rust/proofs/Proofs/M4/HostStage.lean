import Proofs.M4.HostSpace
import Relations.M4.HostContexts
import Relations.M4.HostStorage

/-! The last admission stage of a registered submission. Its verdict is
the first fault of the rules in written order, or admission. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Finishes Surveyed Marked Sequence)

variable {g : graph.Graph} {d : Network} {root : Part} {s : admission.order.Order}

theorem deep (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (seq : Sequence g d root s) : s.after.val.length + 1 ≤ Usize.max := by
  obtain ⟨xs,tour,one,_⟩ := seq.visit
  have dup := (seq.same xs tour).nodup_iff.mp one
  have := dup.length_le_of_subset (surveyed_nodes table here sv)
  have := table.space.parts
  omega

/-- A stop at this stage occurred after the declaration scan. Keep
the order, conflict check, duplicate flag and actual final meter on one
graph. Structural, token and naming violations return before this point. -/
def StopTrace (g : graph.Graph) (root : Part) (acc : Slice host.Access)
    (v : admission.Verdict) : Prop :=
  ∀ reason, v = .Limit reason →
    ChargeLimit g reason ∧ ∃ s,
      admission.order.declarations g root = .ok s ∧
      admission.declarations.conflict g acc s = .ok none ∧
      s.duplicate = none ∧ admission.validation.check g s root = .ok v ∧
      Measured g s root v

theorem measured_stage {e : host.Entry} (table : Table g d) (here : Admit.start e ∈ d.nodes)
    (run : admission.order.declarations g (Admit.start e) = .ok s)
    (heads : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p)
    (rows : ∀ a ∈ g.bodies.val, a.output.val < g.rows.val.length)
    (groups : 2 * g.patterns.val.length < Usize.max)
    (space : g.names.words.val.length < Usize.max) :
    ∃ v, admission.validation.check g s (Admit.start e) = .ok v ∧
      Limits g v ∧ Measured g s (Admit.start e) v ∧ (Stopped g e v ∨ Validated g d e v) := by
  obtain ⟨s',run',seq,sv⟩ := Admit.Walk.survey table here
  cases Result.ok_injective (run.symm.trans run')
  classical
  let keep := fun i => decide (Listed g d (Admit.start e) i)
  have list : ∀ i, keep i = true ↔ Listed g d (Admit.start e) i := by simp [keep]
  have marks := fun i => (list i).trans (sv.listed i).symm
  obtain ⟨xs,tour,one,_⟩ := seq.visit
  have dup := (seq.same xs tour).nodup_iff.mp one
  have stock : Stocked g g.names.words.val.length :=
    ⟨⟨space,groups⟩,rows,by
        intro ps there q mem b eq
        have ok := (heads ps there q mem).1
        unfold HeadRules.capture at eq
        cases kind : q.kind <;> simp only [kind,reduceCtorEq,Option.some.injEq] at eq
        subst eq
        rw [kind] at ok
        exact ok⟩
  obtain ⟨v,go,bounds,measured,out⟩ := validated table here sv marks stock dup (deep table here sv seq)
  refine ⟨v,go,bounds,measured,out.imp (fun hit => ?_) (fun judged => ⟨keep,list,judged⟩)⟩
  have verified (data : DataRoot g (Admit.start e)) :
      PlainResult g (Admit.start e) v ∧ (ShortWalk g (Admit.start e) → v = .Admitted) := by
    obtain ⟨_,actual,ok⟩ := plain_verdict table here sv data
    rwa [Result.ok_injective (go.symm.trans actual)]
  refine ⟨hit,?_,fun data => (verified data).1⟩
  intro small
  have eq := (verified (.empty small.plain)).2 small
  obtain ⟨_,_,_,_,limit⟩ := hit
  rw [limit] at eq
  cases eq

theorem stage {e : host.Entry} (table : Table g d) (here : Admit.start e ∈ d.nodes)
    (run : admission.order.declarations g (Admit.start e) = .ok s)
    (heads : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p)
    (rows : ∀ a ∈ g.bodies.val, a.output.val < g.rows.val.length)
    (groups : 2 * g.patterns.val.length < Usize.max)
    (space : g.names.words.val.length < Usize.max) :
    ∃ v, admission.validation.check g s (Admit.start e) = .ok v ∧
      Limits g v ∧ (Stopped g e v ∨ Validated g d e v) := by
  obtain ⟨v,run',bounds,_,valid⟩ := measured_stage table here run heads rows groups space
  exact ⟨v,run',bounds,valid⟩

end RustM4.HostRules
