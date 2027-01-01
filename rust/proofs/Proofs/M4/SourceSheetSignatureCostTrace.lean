import Proofs.M4.SourceSheetSignatureCostReplay

/-! Compose the actual charges. A refusal, an earlier stop, or an
interrupted turn bypasses the rest of the computation. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open SourceSheetAnswers

variable {o : Opening} {own : graph.Patterns} {n : Nat}

theorem trace (q : Picked o) (ready : Share o q.a 2)
    (heads : Heads o q.h own) (bound : Width q.h own n)
    (rows : Rows q.h q.u q.map) (plain : q.f.spreads = false) :
    Bill q.a q.b (size o + 2) (size o + 8 + n + 1) := by
  have settled := (q.toSettled.answered source_sheet_summaries source_sheet_projection ready).1
  have run := q.choose
  rw [signature.complete] at run
  obtain ⟨start,reopen,run⟩ := returned run
  have clear : q.a.failure = none := ready.clear
  simp only [settled,clear,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte] at run
  obtain ⟨⟨system,g,m⟩,analysis,run⟩ := returned run
  obtain ⟨preparedAt,make,run⟩ := returned run
  obtain ⟨⟨h,last,t⟩,later,run⟩ := returned run
  have clock := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).2
  rw [←clock]
  obtain ⟨cost,decl⟩ := analyze q.toSettled analysis
  split at later
  case isFalse =>
    cases Result.ok_injective later
    exact cost.more (by omega) (by omega)
  next ok =>
  have active : m.failure = none := by simpa using ok
  obtain ⟨empty,uses⟩ := opening o.start.fields.choices reopen
  obtain ⟨known,order,graph⟩ := declared q.toSettled heads empty uses (decl active)
  subst g
  have init := prepared empty known order make
  obtain ⟨⟨d,k,u⟩,decision,later⟩ := returned later
  obtain ⟨bill,same,full⟩ := select init rows (by rw [q.toSettled.order.1]; simp)
    q.toSettled.order.2.1 bound decision
  have paid := cost.trans bill
  subst k
  obtain ⟨refused,_,later⟩ := returned later
  split at later
  · cases Result.ok_injective later
    exact paid.more le_rfl (by omega)
  split at later
  · next free =>
    have active : u.failure = none := by simpa using free
    exact (paid.trans (prepareRewrite (full active) rows plain later)).more le_rfl (by omega)
  cases Result.ok_injective later
  exact paid.more le_rfl (by omega)

end RustM4.Sheet.SourceSheetSignatureCost
