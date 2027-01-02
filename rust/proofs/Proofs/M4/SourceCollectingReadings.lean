import Proofs.M4.SourceCollectingReader
import Proofs.M4.SourceCollectingEmit
import Proofs.M4.SourceScheduledReadingsSigned
import Proofs.M4.SourceScheduledReadingsStructure

/-! The metered reader of the clauses on the state of a derived program. Its
clock starts anew with the limit of the resolution. That limit, the number
of ordered bodies and the number of all bodies bound every table. -/

namespace RustM4.Configured.SourceCollecting

open Aeneas Aeneas.Std Result katlang_kernel SourceAdmission.SourceBranches SourceExposing
open SourceScheduledSettlement (finishes)
open SourceScheduledChecks (Stamped Finite Deep)
open SourceScheduledReadings (Ending)

variable {g : graph.Graph} {l : Loaded} {a b : Analysis} {d : materialization.Deferred}
  {s : scope.Scopes} {r : reports.Reports} {e : exposure.Exposure} {m : budget.Meter}
  {i : graph.Instance}

private theorem deep_finite {h : Nat} {n : graph.Node} (deep : Deep g h n) : Finite g n := by
  induction deep with
  | @intro h n e xs read list _ ih =>
    refine .intro read fun q k x c dot => ?_
    rw [dot] at list
    cases Option.some.inj list
    exact ih (Ownership.tagged .Receiver q) (by simp)

/-- Identification changes none of these fields of a body. -/
theorem stamped_body (h : Stamped l a b d g) {x : graph.Algorithm} {j : Nat}
    (read : g.bodies.val[j]? = some x) : ∃ y, b.program.bodies.val[j]? = some y ∧
      y.opens = x.opens ∧ y.kind = x.kind ∧ y.output = x.output := by
  have same := congrArg (fun xs : List graph.Algorithm => xs[j]?)
    (Access.Placement.identity_stamp h.stamped).fields
  simp only [List.getElem?_map,read,Option.map_some] at same
  obtain ⟨y,old,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have one := congrArg graph.Algorithm.opens eq
  have two := congrArg graph.Algorithm.kind eq
  have three := congrArg graph.Algorithm.output eq
  exact ⟨y,old,one,two,three⟩

/-- The targets that an ordered body opens have receiver chains that end. -/
private theorem aims_finite (h : Derived l a b d g s r e m i) : ∀ j ∈ s.order.val, ∀ x v,
    g.bodies.val[j.val]? = some x → g.rows.val[x.opens.val]? = some v →
      ∀ n ∈ v.val, Finite g n := by
  intro j hit x v read row n mem
  have order : s.order = b.scopes.order := by rw [h.covers.frame]
  obtain ⟨y,old,eq,_⟩ := stamped_body h.toStamped read
  obtain ⟨nodes,rows,_⟩ := SourceScheduledReadings.storages h.toStamped
  have deep := (h.facts.targets j (order ▸ hit) y v old (by rw [rows,eq]; exact row) n mem).1
  exact SourceScheduledReadings.finite_along nodes (deep_finite deep)

/-- The limit of the work and the number of bodies bound every table. -/
theorem limits (cap : Capped) (h : Derived l a b d g s r e m i) :
    m.max_work.val ≤ 171798708224 ∧ 16 * m.max_work.val ≤ Usize.max ∧
      g.bodies.val.length + g.members.val.length ≤ 33554432 ∧ s.order.val.length ≤ 2097152 := by
  have same := (source_planned_emission l a b d g s r e m i h).limit
  have order : s.order = b.scopes.order := by rw [h.covers.frame]
  rw [same,order]
  exact ⟨SourceScheduledReadings.resolved_work h.toStood h.complete,cap.stood h.toStood,
    h.toStamped.sized.count,order_few h.toStood⟩

/-- The reader returns with an aligned table of pieces. -/
theorem source_planned_reading (cap : Capped) : SourceExposing.Reading := by
  intro l a b d g s r e m i h ends
  have view := h.toJudged.toCovered.mapped
  obtain ⟨work,small,count,few⟩ := limits cap h
  have top : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  exact finishes (Reader.read_runs view
    (SourceScheduledReadings.rewritten_signed h.toStood h.complete)
    (SourceScheduledReadings.ends_along h.toStamped ends) (aims_finite h) m work
    (by omega) (by omega) (by omega) e b.selection)

end RustM4.Configured.SourceCollecting
